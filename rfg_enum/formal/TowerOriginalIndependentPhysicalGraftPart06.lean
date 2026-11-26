module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables
public import TowerOriginalIndependentPhysicalGraftPart05
import all TowerOriginalIndependentPhysicalGraftPart05

@[expose] public section

/-! FR465: ENTIRE original graph and all-fuel native census over ALL distinct
numeric physical profiles, with both naming divisions and reference independence.
Returned-node routed recurrence and SOURCE/cache/PROGRAM remain open. -/

set_option autoImplicit false


namespace ReducibleFlow.Formal
open Classical
universe u w

section RawMissDivmod
variable {A : Type w} (assemblyModels : A → Prop)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (assemblyCorrect : ∀ rows size present cache,assemblyModels cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
      assemblyModels (assemblyQuery rows size present cache).2)

include assemblyCorrect in
/-- The SAME actual parent miss, now with proved recursive cache callbacks,
    has nonnegative tmp coefficients and exact J! remainders at EVERY raw key
    and cone stratum. No smaller-child semantic contract remains. -/
theorem marked_tower_level_raw_cached_miss_ENTIRE_original_divmod
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (wanted : MarkedTowerLevelLiteralParentKey) (c : Nat)
    (cache : MarkedTowerLevelRawCache A) (valid : MarkedTowerLevelRawCacheModels assemblyModels cache) :
    let value := weightedTableLookup (markedTowerLevelCachedRawStratumTable
      (h := h) (marks := marks) (children := children) (ret := ret) listing
      (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)))
      (markedTowerLevelRawAssemblyQuery assemblyQuery) c cache).1 wanted
    0≤value ∧ value.toNat % Factorial c=0 := by
  have slots : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ current,MarkedTowerLevelRawCacheModels assemblyModels current →
      (∀ observe,weightedTableObservation
        (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)) signature current).1 observe=
        weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
      ((markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)) signature current).1=[] ↔
        markedTowerLevelMappedSlot signature=[]) ∧
      MarkedTowerLevelRawCacheModels assemblyModels
        (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)) signature current).2 := by
    intro signature _ smaller current models
    have result := marked_tower_level_raw_cached_miss_ENTIRE_slot_contract assemblyModels assemblyQuery assemblyCorrect
      (listing.elements.length-1) signature smaller current models
    exact ⟨result.1.1,result.1.2,result.2⟩
  exact marked_tower_level_cached_raw_stratum_table_ENTIRE_exact_divmod listing colors
    (MarkedTowerLevelRawCacheModels assemblyModels)
    (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)))
    (markedTowerLevelRawAssemblyQuery assemblyQuery) slots
    (marked_tower_level_raw_assembly_query_ENTIRE_dictionary assemblyModels assemblyQuery assemblyCorrect)
    wanted c cache valid

include assemblyCorrect in
/-- Every valid cache (including all intermediate stratum states) gives the
    ENTIRE original graph-fiber count in the very numeric body used by the
    actual parent MISS before its insertion. -/
theorem marked_tower_level_raw_cached_miss_ENTIRE_original_graph
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (wanted : MarkedTowerLevelLiteralParentKey)
    (cache : MarkedTowerLevelRawCache A) (valid : MarkedTowerLevelRawCacheModels assemblyModels cache) :
    weightedTableLookup (markedTowerLevelNumericRawMiss
      (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)))
      (markedTowerLevelRawAssemblyQuery assemblyQuery) (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome cache).1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted)⟩ : Int) := by
  have slots : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ current,MarkedTowerLevelRawCacheModels assemblyModels current →
      (∀ observe,weightedTableObservation
        (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)) signature current).1 observe=
        weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
      ((markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)) signature current).1=[] ↔
        markedTowerLevelMappedSlot signature=[]) ∧
      MarkedTowerLevelRawCacheModels assemblyModels
        (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)) signature current).2 := by
    intro signature _ smaller current models
    have result := marked_tower_level_raw_cached_miss_ENTIRE_slot_contract assemblyModels assemblyQuery assemblyCorrect
      (listing.elements.length-1) signature smaller current models
    exact ⟨result.1.1,result.1.2,result.2⟩
  have result := marked_tower_level_numeric_raw_miss_ENTIRE_dictionary (MarkedTowerLevelRawCacheModels assemblyModels)
    (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel assemblyQuery (listing.elements.length-1)))
    (markedTowerLevelRawAssemblyQuery assemblyQuery) (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome slots
    (marked_tower_level_raw_assembly_query_ENTIRE_dictionary assemblyModels assemblyQuery assemblyCorrect) cache valid
  exact (result.2.1 wanted).trans (marked_tower_level_reduced_dictionary_ENTIRE_original_graph_lookup listing colors wanted)

end RawMissDivmod
end ReducibleFlow.Formal



namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerAssemblyRawKey := Nat × Nat × Nat × Bool
abbrev MarkedTowerAssemblyCacheKey := Nat × Nat × Nat × Bool

def markedTowerAssemblyPlainKey (key : MarkedTowerAssemblyRawKey) : Nat × Nat × Bool :=
  (key.1,key.2.2.1,key.2.2.2)

def markedTowerAssemblyDPPlainQuery (c freeCount allowedMask : Nat) (present : Bool)
    (up : Fin c → Bool) (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionGeneratedOrbitQuery (finListing c) (fun i => allowedMask.testBit i.val) up
    (freeCount-bitValue present) present key

/-- The protected generated-shape/memo DP, retaining the literal full exit
    mask in EVERY raw key. Finite key bounds come from the assembly carrier. -/
noncomputable def markedTowerAssemblyDPPackedTable (c freeCount allowedMask : Nat) (present : Bool) :
    FiniteWeightedTable MarkedTowerAssemblyRawKey :=
  weightedTableCompact ((computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.flatMap
    (fun up => (levelAssemblyFinitePlainKeyListing c freeCount).elements.map (fun key =>
      let plain := levelAssemblyFinitePlainKeyValue key
      ((plain.1,markedTowerLevelLiteralPackedMask (List.ofFn up),plain.2.1,plain.2.2),
        markedTowerAssemblyDPPlainQuery c freeCount allowedMask present up plain))))

def markedTowerAssemblyRawAccepted (forcedMask : Nat) (present : Bool) (key : MarkedTowerAssemblyRawKey) : Prop :=
  key.2.1 &&& forcedMask=forcedMask ∧ markedTowerLevelLiteralAssemblyGuard present (markedTowerAssemblyPlainKey key)=true

/-- The exact two filters applied AFTER _ff_asm returns: required exits and
    absent-return rejection; then forget the exit mask in the parent key. -/
noncomputable def markedTowerAssemblyPostFilter (forcedMask : Nat) (present : Bool)
    (table : FiniteWeightedTable MarkedTowerAssemblyRawKey) : FiniteWeightedTable (Nat × Nat × Bool) :=
  weightedTableCompact (weightedTableBind table (fun key =>
    if markedTowerAssemblyRawAccepted forcedMask present key then [(markedTowerAssemblyPlainKey key,1)] else []))

theorem marked_tower_assembly_post_filter_ENTIRE_observation
    (forcedMask : Nat) (present : Bool) (table : FiniteWeightedTable MarkedTowerAssemblyRawKey)
    (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (markedTowerAssemblyPostFilter forcedMask present table) observe=
      weightedTableObservation table (fun key =>
        if markedTowerAssemblyRawAccepted forcedMask present key then observe (markedTowerAssemblyPlainKey key) else 0) := by
  rw [markedTowerAssemblyPostFilter,weighted_table_compact_observation,weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro key
  split <;> simp [weightedTableObservation]

/-- Arbitrary-order cached packed tables can be used without changing ANY
    signed parent observation, even with duplicates and zero entries. -/
theorem marked_tower_assembly_post_filter_ENTIRE_transport
    (forcedMask : Nat) (present : Bool) (first second : FiniteWeightedTable MarkedTowerAssemblyRawKey)
    (same : ∀ observe,weightedTableObservation first observe=weightedTableObservation second observe)
    (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (markedTowerAssemblyPostFilter forcedMask present first) observe=
      weightedTableObservation (markedTowerAssemblyPostFilter forcedMask present second) observe := by
  rw [marked_tower_assembly_post_filter_ENTIRE_observation,marked_tower_assembly_post_filter_ENTIRE_observation]
  exact same _

theorem marked_tower_source_table_ENTIRE_flatMap_observation {X K : Type}
    (xs : List X) (tables : X → FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (xs.flatMap tables) observe=
      (xs.map (fun x => weightedTableObservation (tables x) observe)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,weighted_table_observation_append,ih]
    rfl

/-- The literal raw packed DP table and post-query filters equal the entire
    previously proved assembly callback, for every remaining numeric budget.
    This is a loop/representation bridge, not a coefficient oracle. -/
theorem marked_tower_assembly_packed_ENTIRE_literal_callback
    (rows : List LevelSlotSignature) (freeCount : Nat) (present : Bool) (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (markedTowerAssemblyPostFilter (markedTowerLevelLiteralMaskPair rows).2 present
      (markedTowerAssemblyDPPackedTable rows.length freeCount (markedTowerLevelLiteralMaskPair rows).1 present)) observe=
      weightedTableObservation (markedTowerLevelLiteralAssemblyTable
        (markedTowerLevelLiteralWordArray rows.length rows) freeCount present) observe := by
  rw [marked_tower_assembly_post_filter_ENTIRE_observation,markedTowerAssemblyDPPackedTable,
    weighted_table_compact_observation,marked_tower_source_table_ENTIRE_flatMap_observation]
  rw [markedTowerLevelLiteralAssemblyTable,weighted_table_compact_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def]
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  have array := marked_tower_level_literal_array_ENTIRE_list rows
  unfold markedTowerLevelLiteralAssemblyQuery
  rw [array]
  by_cases returned : markedTowerLevelLiteralAssemblyGuard present (levelAssemblyFinitePlainKeyValue key)=true
  · have bit : markedTowerLevelLiteralAssemblyGuard present (levelAssemblyFinitePlainKeyValue key)=true := returned
    rw [show markedTowerLevelLiteralAssemblyGuard present (levelAssemblyFinitePlainKeyValue key)=true from returned]
    simp only [ite_true]
    rw [←sum_map_mul_right_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro up _
    unfold markedTowerAssemblyRawAccepted markedTowerAssemblyPlainKey markedTowerAssemblyDPPlainQuery
    dsimp only
    by_cases exits : markedTowerLevelLiteralPackedMask (List.ofFn up) &&& (markedTowerLevelLiteralMaskPair rows).2=
        (markedTowerLevelLiteralMaskPair rows).2
    · simp only [exits,bit,and_self,ite_true]
    · simp only [exits,false_and,ite_false,Int.mul_zero,Int.zero_mul]
  · have bit : markedTowerLevelLiteralAssemblyGuard present (levelAssemblyFinitePlainKeyValue key)=false :=
      Bool.eq_false_iff.mpr returned
    rw [bit]
    simp only [Bool.false_eq_true,ite_false,Int.zero_mul]
    simp only [markedTowerAssemblyRawAccepted,markedTowerAssemblyPlainKey,bit,
      Bool.false_eq_true,and_false,ite_false,Int.mul_zero]
    exact sum_map_zero_integer _

end ReducibleFlow.Formal



namespace ReducibleFlow.Formal
open Classical
universe u

/-- The literal asm key; the plain DP namespace uses the same numeric fields
    with fixed dptree tag and both refinement flags false. -/
def MarkedTowerAssemblyTableCorrect (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerAssemblyRawKey) : Prop :=
  ∀ observe,weightedTableObservation table observe=
    weightedTableObservation (markedTowerAssemblyDPPackedTable key.1 key.2.1 key.2.2.1 key.2.2.2) observe

/-- Optional asm namespace distinguishes uninitialized state from an empty
    initialized dictionary. The DP namespace is disjoint from asm and lvl. -/
structure MarkedTowerAssemblyCache where
  asm : Option (List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerAssemblyRawKey))
  dptree : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerAssemblyRawKey)

def MarkedTowerAssemblyCacheModels (cache : MarkedTowerAssemblyCache) : Prop :=
  (match cache.asm with
    | none => True
    | some entries => MarkedTowerSourceMemoModels MarkedTowerAssemblyTableCorrect entries) ∧
  MarkedTowerSourceMemoModels MarkedTowerAssemblyTableCorrect cache.dptree

/-- Literal plain _ffdp_solve hit/miss. Immutable lists model its returned
    dictionary copy; no later caller mutates a cached DP dictionary. -/
noncomputable def markedTowerAssemblyDPCached (key : MarkedTowerAssemblyCacheKey)
    (cache : MarkedTowerAssemblyCache) : FiniteWeightedTable MarkedTowerAssemblyRawKey × MarkedTowerAssemblyCache :=
  match markedTowerSourceMemoFind key cache.dptree with
  | some table => (table,cache)
  | none =>
    let table := markedTowerAssemblyDPPackedTable key.1 key.2.1 key.2.2.1 key.2.2.2
    (table,{cache with dptree := markedTowerSourceMemoStore key table cache.dptree})

theorem marked_tower_assembly_dp_cached_ENTIRE_dictionary
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerAssemblyCache)
    (valid : MarkedTowerAssemblyCacheModels cache) :
    MarkedTowerAssemblyTableCorrect key (markedTowerAssemblyDPCached key cache).1 ∧
    MarkedTowerAssemblyCacheModels (markedTowerAssemblyDPCached key cache).2 := by
  cases found : markedTowerSourceMemoFind key cache.dptree with
  | some table =>
    simp only [markedTowerAssemblyDPCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.2 table found,valid⟩
  | none =>
    have correct : MarkedTowerAssemblyTableCorrect key
        (markedTowerAssemblyDPPackedTable key.1 key.2.1 key.2.2.1 key.2.2.2) := fun _ => rfl
    simp only [markedTowerAssemblyDPCached,found]
    exact ⟨correct,valid.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2 correct⟩

/-- Actual initialization precedes asm lookup; a miss removes zero DP rows
    and stores the returned literal table. The loader is empty for the authorized
    source snapshot without an adjacent JSON file. -/
noncomputable def markedTowerAssemblyRawCached
    (loaded : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerAssemblyCache) :
    FiniteWeightedTable MarkedTowerAssemblyRawKey × MarkedTowerAssemblyCache :=
  let entries := cache.asm.getD loaded
  let initialized := {cache with asm := some entries}
  match markedTowerSourceMemoFind key entries with
  | some table => (table,initialized)
  | none =>
    let run := markedTowerAssemblyDPCached key initialized
    let table := weightedTableRemoveZeros run.1
    (table,{run.2 with asm := some (markedTowerSourceMemoStore key table entries)})

theorem marked_tower_assembly_raw_cached_ENTIRE_dictionary
    (loaded : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (loaderCorrect : MarkedTowerSourceMemoModels MarkedTowerAssemblyTableCorrect loaded)
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerAssemblyCache)
    (valid : MarkedTowerAssemblyCacheModels cache) :
    MarkedTowerAssemblyTableCorrect key (markedTowerAssemblyRawCached loaded key cache).1 ∧
    MarkedTowerAssemblyCacheModels (markedTowerAssemblyRawCached loaded key cache).2 := by
  have entriesCorrect : MarkedTowerSourceMemoModels MarkedTowerAssemblyTableCorrect (cache.asm.getD loaded) := by
    cases same : cache.asm with
    | none => exact loaderCorrect
    | some entries => simpa only [same,Option.getD_some] using valid.1
  have initialized : MarkedTowerAssemblyCacheModels {cache with asm := some (cache.asm.getD loaded)} :=
    ⟨entriesCorrect,valid.2⟩
  cases found : markedTowerSourceMemoFind key (cache.asm.getD loaded) with
  | some table =>
    exact ⟨by simpa only [markedTowerAssemblyRawCached,found] using
        marked_tower_source_memo_ENTIRE_find _ _ _ entriesCorrect table found,
      by simpa only [markedTowerAssemblyRawCached,found] using initialized⟩
  | none =>
    have dp := marked_tower_assembly_dp_cached_ENTIRE_dictionary key _ initialized
    have filtered : MarkedTowerAssemblyTableCorrect key
        (weightedTableRemoveZeros (markedTowerAssemblyDPCached key {cache with asm := some (cache.asm.getD loaded)}).1) := by
      intro observe
      rw [weighted_table_remove_zeros_observation]
      exact dp.1 observe
    simp only [markedTowerAssemblyRawCached,found]
    exact ⟨filtered,marked_tower_source_memo_ENTIRE_store _ _ _ _ entriesCorrect filtered,dp.2.2⟩

/-- The exact assembly callback, including actual packed masks and both
    parent-side filters. Arbitrary certified loaded dictionaries are supported;
    cold absent-file execution uses loaded=[]. -/
noncomputable def markedTowerAssemblyCachedSource
    (loaded : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool) (cache : MarkedTowerAssemblyCache) :
    FiniteWeightedTable (Nat × Nat × Bool) × MarkedTowerAssemblyCache :=
  let run := markedTowerAssemblyRawCached loaded (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present) cache
  (markedTowerAssemblyPostFilter (markedTowerLevelLiteralMaskPair rows).2 present run.1,run.2)

theorem marked_tower_assembly_cached_source_ENTIRE_callback
    (loaded : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (loaderCorrect : MarkedTowerSourceMemoModels MarkedTowerAssemblyTableCorrect loaded)
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool) (cache : MarkedTowerAssemblyCache)
    (valid : MarkedTowerAssemblyCacheModels cache) :
    (∀ observe,weightedTableObservation (markedTowerAssemblyCachedSource loaded rows size present cache).1 observe=
      weightedTableObservation (markedTowerLevelLiteralAssemblyTable
        (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
    MarkedTowerAssemblyCacheModels (markedTowerAssemblyCachedSource loaded rows size present cache).2 := by
  have raw := marked_tower_assembly_raw_cached_ENTIRE_dictionary loaded loaderCorrect
    (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present) cache valid
  refine ⟨?_,raw.2⟩
  intro observe
  exact (marked_tower_assembly_post_filter_ENTIRE_transport _ _ _ _ raw.1 observe).trans
    (marked_tower_assembly_packed_ENTIRE_literal_callback rows size present observe)

def markedTowerAssemblyColdCache : MarkedTowerAssemblyCache := ⟨none,[]⟩

theorem marked_tower_assembly_ENTIRE_cold_models : MarkedTowerAssemblyCacheModels markedTowerAssemblyColdCache :=
  ⟨True.intro,marked_tower_source_memo_ENTIRE_empty _⟩

/-- No child or assembly semantic callback is assumed: all recursive cache
    namespaces start empty and execute the generated DP. This total mathematical
    extension is paired below with the actual query-domain safety invariant. -/
theorem marked_tower_level_assembly_cached_ENTIRE_cold_dictionary
    (size mu chi : Nat) (present : Bool) :
    let run := markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi present
      ⟨[],[],markedTowerAssemblyColdCache⟩
    MarkedTowerLevelRawTableCorrect (size,mu,chi,present) run.1 ∧
    MarkedTowerLevelRawCacheModels MarkedTowerAssemblyCacheModels run.2 ∧
    markedTowerSourceMemoFind (size,mu,chi,present) run.2.levels=some run.1 := by
  exact marked_tower_level_raw_cached_source_ENTIRE_cold_dictionary MarkedTowerAssemblyCacheModels
    (markedTowerAssemblyCachedSource [])
    (marked_tower_assembly_cached_source_ENTIRE_callback [] (marked_tower_source_memo_ENTIRE_empty _))
    size mu chi present markedTowerAssemblyColdCache marked_tower_assembly_ENTIRE_cold_models

/-- Every original physical graph fiber equals the complete cold DP-backed
    raw execution at EVERY raw key, with actual return and color populations. -/
theorem marked_tower_level_assembly_cached_ENTIRE_cold_original_graph
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (wanted : MarkedTowerLevelLiteralParentKey) :
    weightedTableLookup (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource [])
      (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
      ⟨[],[],markedTowerAssemblyColdCache⟩).1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted)⟩ : Int) := by
  exact marked_tower_level_raw_cached_source_ENTIRE_cold_original_graph MarkedTowerAssemblyCacheModels
    (markedTowerAssemblyCachedSource [])
    (marked_tower_assembly_cached_source_ENTIRE_callback [] (marked_tower_source_memo_ENTIRE_empty _))
    listing colors wanted markedTowerAssemblyColdCache marked_tower_assembly_ENTIRE_cold_models

end ReducibleFlow.Formal



namespace ReducibleFlow.Formal
open Classical
universe u v w

/-- The source conserves all four independent stocks at each actual descriptor
    step. In particular, Nat subtraction never silently erases a return vertex. -/
theorem marked_tower_level_literal_step_ENTIRE_budget
    (size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (budget : size=mu+chi+phi+bitValue present)
    (signature : LevelSlotSignature)
    (member : signature∈markedTowerLevelLiteralSourceSteps size mu chi phi present previous) :
    size-signature.size=(mu-signature.markCount)+(chi-signature.childCount)+
      (phi-levelSlotSignatureFiller signature)+bitValue (markedTowerLevelRemainingReturn present signature.absorbed) := by
  have filtered := List.mem_filter.mp member
  have spec := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp filtered.1
  have filler := (of_decide_eq_true filtered.2).1
  have remaining := marked_tower_level_remaining_return_ENTIRE_bit present signature.absorbed spec.2.2.2.2.2.1
  unfold levelSlotSignatureFiller at *
  omega

theorem marked_tower_level_state_flatMap_ENTIRE_congr
    {X : Type u} {Y : Type v} {Cache : Type w}
    (first second : X → Cache → List Y × Cache) (xs : List X)
    (same : ∀ x∈xs,∀ cache,first x cache=second x cache) (cache : Cache) :
    markedTowerLevelStateFlatMap first xs cache=markedTowerLevelStateFlatMap second xs cache := by
  induction xs generalizing cache with
  | nil => rfl
  | cons x xs ih =>
    simp only [markedTowerLevelStateFlatMap,same x List.mem_cons_self cache]
    rw [ih (fun y member => same y (List.mem_cons_of_mem _ member))]

/-- Entire cache-threaded DFS is insensitive to ANY behavior of an assembly
    callback outside ff>=rflag. The actual stock invariant supplies this domain
    at every queried leaf, independent of cached child values and pruning. -/
theorem marked_tower_level_cached_dfs_ENTIRE_assembly_domain
    {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (first second : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (same : ∀ rows size present,bitValue present≤size → ∀ cache,first rows size present cache=second rows size present cache)
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (rows : List LevelSlotSignature) (slots : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey))
    (budget : size=mu+chi+phi+bitValue present) (cache : Cache) :
    markedTowerLevelCachedDFS slotQuery first left size mu chi phi present previous rows slots cache=
    markedTowerLevelCachedDFS slotQuery second left size mu chi phi present previous rows slots cache := by
  induction left generalizing size mu chi phi present previous rows slots cache with
  | zero =>
    simp only [markedTowerLevelCachedDFS]
    split
    · rw [same rows size present (by omega) cache]
    · rfl
  | succ left ih =>
    simp only [markedTowerLevelCachedDFS]
    apply marked_tower_level_state_flatMap_ENTIRE_congr
    intro signature member current
    split
    · rfl
    · exact ih _ _ _ _ _ _ _ _
        (marked_tower_level_literal_step_ENTIRE_budget size mu chi phi present previous budget signature member) _

/-- All numeric miss paths, including rejected budgets and every J stratum,
    query assembly only in the constructor's valid free/return domain. -/
theorem marked_tower_level_numeric_raw_miss_ENTIRE_assembly_domain
    {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey × Cache)
    (first second : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat × Nat × Bool) × Cache)
    (same : ∀ rows size present,bitValue present≤size → ∀ cache,first rows size present cache=second rows size present cache)
    (size mu chi : Nat) (present : Bool) (cache : Cache) :
    markedTowerLevelNumericRawMiss slotQuery first size mu chi present cache=
      markedTowerLevelNumericRawMiss slotQuery second size mu chi present cache := by
  unfold markedTowerLevelNumericRawMiss
  split
  · rename_i guard
    have budget : size=mu+chi+(size-mu-chi-bitValue present)+bitValue present := by omega
    have strata : ∀ c : Fin (size+1),∀ current,
        markedTowerLevelNumericRawStratum slotQuery first size mu chi present c.val current=
        markedTowerLevelNumericRawStratum slotQuery second size mu chi present c.val current := by
      intro c current
      have dfs := marked_tower_level_cached_dfs_ENTIRE_assembly_domain slotQuery first second same
        c.val size mu chi (size-mu-chi-bitValue present) present none [] [] budget current
      simp only [markedTowerLevelNumericRawStratum,dfs]
    rw [marked_tower_level_state_flatMap_ENTIRE_congr _ _ _ (fun c _ current => strata c current)]
  · rfl

/-- The WHOLE size-founded recursive execution, including all child, mapped,
    lvl and assembly caches, is unchanged by arbitrary off-domain assembly
    behavior. This discharges the real _FFDP negative-free error boundary. -/
theorem marked_tower_level_raw_cached_fuel_ENTIRE_assembly_domain
    {A : Type w}
    (first second : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (same : ∀ rows size present,bitValue present≤size → ∀ cache,first rows size present cache=second rows size present cache)
    (fuel size mu chi : Nat) (present : Bool) (cache : MarkedTowerLevelRawCache A) :
    markedTowerLevelRawCachedFuel first fuel size mu chi present cache=
    markedTowerLevelRawCachedFuel second fuel size mu chi present cache := by
  induction fuel generalizing size mu chi present cache with
  | zero => rfl
  | succ fuel ih =>
    have children : markedTowerLevelRawCachedFuel first fuel=markedTowerLevelRawCachedFuel second fuel := by
      funext n m c p current
      exact ih n m c p current
    have assemblies : ∀ rows n p,bitValue p≤n → ∀ current,
        markedTowerLevelRawAssemblyQuery first rows n p current=markedTowerLevelRawAssemblyQuery second rows n p current := by
      intro rows n p valid current
      simp only [markedTowerLevelRawAssemblyQuery,same rows n p valid current.assembly]
    simp only [markedTowerLevelRawCachedFuel,children]
    split
    · rfl
    · rw [marked_tower_level_numeric_raw_miss_ENTIRE_assembly_domain _ _ _ assemblies]

theorem marked_tower_level_raw_cached_source_ENTIRE_assembly_domain
    {A : Type w}
    (first second : List LevelSlotSignature → Nat → Bool → A → FiniteWeightedTable (Nat × Nat × Bool) × A)
    (same : ∀ rows size present,bitValue present≤size → ∀ cache,first rows size present cache=second rows size present cache)
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerLevelRawCache A) :
    markedTowerLevelRawCachedSource first size mu chi present cache=
    markedTowerLevelRawCachedSource second size mu chi present cache :=
  marked_tower_level_raw_cached_fuel_ENTIRE_assembly_domain first second same (size+1) size mu chi present cache

end ReducibleFlow.Formal



namespace ReducibleFlow.Formal
open Classical

/-- Literal full raw key of a genuine assembly, before either parent filter. -/
noncomputable def markedTowerAssemblyPhysicalRawKey {c f : Nat}
    (data : LevelAssemblyData (Fin c) (Fin f)) (ret : Option (Fin f)) : MarkedTowerAssemblyRawKey :=
  let plain := levelAssemblyPlainKey (finListing c) (finListing f) data ret
  (plain.1,markedTowerLevelLiteralPackedMask (List.ofFn (fun i => decide (data.focus i=none))),plain.2.1,plain.2.2)

/-- ALL exit masks and ALL plain keys are the complete finite physical
    assembly population, with the original terminal weight. This derives key
    bounds from actual data; no finite-prefix agreement supplies the bridge. -/
theorem marked_tower_assembly_packed_ENTIRE_original_observation
    (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerAssemblyDPPackedTable c f allowed ret.isSome) observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => (levelPlainTerminalWeight (finListing f) assembly.val ret : Int)*
          observe (markedTowerAssemblyPhysicalRawKey assembly.val ret))).sum := by
  let population := levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret
  let masks := computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)
  let pack := fun (up : Fin c → Bool) (plain : Nat × Nat × Bool) =>
    (plain.1,markedTowerLevelLiteralPackedMask (List.ofFn up),plain.2.1,plain.2.2)
  have each : ∀ up : Fin c → Bool,
      ((levelAssemblyFinitePlainKeyListing c f).elements.map (fun key =>
        markedTowerAssemblyDPPlainQuery c f allowed ret.isSome up (levelAssemblyFinitePlainKeyValue key)*
          observe (pack up (levelAssemblyFinitePlainKeyValue key)))).sum=
      (population.elements.map (fun assembly =>
        (if (fun i => assembly.val.focus i=none)=(fun i => up i=true) then
          (levelPlainTerminalWeight (finListing f) assembly.val ret : Int) else 0)*
          observe (pack up (levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret)))).sum := by
    intro up
    apply marked_tower_level_assembly_ENTIRE_projected_integer_grouping
      population.elements (levelAssemblyFinitePlainKeyListing c f)
      (fun assembly => levelAssemblyFinitePlainKeyOfData assembly.val ret)
      (fun assembly => if (fun i => assembly.val.focus i=none)=(fun i => up i=true) then
        (levelPlainTerminalWeight (finListing f) assembly.val ret : Int) else 0)
      (fun assembly => pack up (levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret))
      (fun key => pack up (levelAssemblyFinitePlainKeyValue key)) _ observe (fun _ => rfl)
    intro key
    have query := layer_plain_production_generated_orbit_query_assembly (finListing c) (finListing f)
      (fun i => allowed.testBit i.val) up ret (levelAssemblyFinitePlainKeyValue key)
    rw [fin_listing_length] at query
    change _=layerPlainProductionGeneratedOrbitQuery _ _ _ _ _ _
    rw [query]
    unfold levelAssemblyExitMaskedTable
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    rw [levelPlainDataWeight]
    have eqkey := level_assembly_finite_plain_key_eq_iff assembly.val ret key
    by_cases mask : (fun i => assembly.val.focus i=none)=(fun i => up i=true)
    · by_cases selected : levelAssemblyFinitePlainKeyOfData assembly.val ret=key
      · simp only [mask,selected,eqkey.mp selected,ite_true]
      · simp only [mask,selected,show ¬levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret=levelAssemblyFinitePlainKeyValue key from fun same => selected (eqkey.mpr same),ite_true,ite_false]
    · by_cases selected : levelAssemblyFinitePlainKeyOfData assembly.val ret=key <;>
        simp only [mask,selected,ite_true,ite_false]
  rw [markedTowerAssemblyDPPackedTable,weighted_table_compact_observation,
    marked_tower_source_table_ENTIRE_flatMap_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def]
  change (masks.elements.map (fun up => _)).sum=_
  refine (congrArg List.sum (List.map_congr_left (l := masks.elements) (fun up _ => each up))).trans ?_
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  let actual : Fin c → Bool := fun i => decide (assembly.val.focus i=none)
  have equality : ∀ up : Fin c → Bool,
      ((fun i => assembly.val.focus i=none)=(fun i => up i=true)) ↔ up=actual := by
    intro up
    constructor
    · intro same
      funext i
      have point := congrFun same i
      change up i=decide (assembly.val.focus i=none)
      cases bit : up i <;> simp_all
    · intro same
      subst up
      funext i
      exact propext (by simp only [actual,decide_eq_true_eq])
  have summands : ∀ up : Fin c → Bool,
      (if (fun i => assembly.val.focus i=none)=(fun i => up i=true) then
        (levelPlainTerminalWeight (finListing f) assembly.val ret : Int) else 0)*
        observe (pack up (levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret))=
      if up=actual then (levelPlainTerminalWeight (finListing f) assembly.val ret : Int)*
        observe (markedTowerAssemblyPhysicalRawKey assembly.val ret) else 0 := by
    intro up
    by_cases same : up=actual
    · subst up
      rw [ite_eq_left ((equality actual).mpr rfl),ite_eq_left rfl]
      rfl
    · rw [ite_eq_right same,ite_eq_right (fun selected => same ((equality up).mp selected)),Int.zero_mul]
  exact (congrArg List.sum (List.map_congr_left (fun up _ => summands up))).trans
    (sum_map_single_integer masks.nodup actual (masks.complete actual) _)

/-- In particular the full packed key, unbounded in every Nat coordinate,
    has exactly the original weighted assembly fiber; no omitted key is hidden
    by the later forced-exit filter. -/
theorem marked_tower_assembly_packed_ENTIRE_original_key
    (c f allowed : Nat) (ret : Option (Fin f)) (wanted : MarkedTowerAssemblyRawKey) :
    weightedTableLookup (markedTowerAssemblyDPPackedTable c f allowed ret.isSome) wanted=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => if markedTowerAssemblyPhysicalRawKey assembly.val ret=wanted then
          (levelPlainTerminalWeight (finListing f) assembly.val ret : Int) else 0)).sum := by
  have all := marked_tower_assembly_packed_ENTIRE_original_observation c f allowed ret
    (fun key => if key=wanted then 1 else 0)
  refine all.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  split <;> simp only [Int.mul_one,Int.mul_zero]

end ReducibleFlow.Formal



namespace ReducibleFlow.Formal
open Classical
universe u

/-- A DP hit returns its literal stored dictionary copy without mutation. -/
theorem marked_tower_assembly_dp_cached_ENTIRE_hit
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerAssemblyCache)
    (table : FiniteWeightedTable MarkedTowerAssemblyRawKey)
    (found : markedTowerSourceMemoFind key cache.dptree=some table) :
    markedTowerAssemblyDPCached key cache=(table,cache) := by
  simp only [markedTowerAssemblyDPCached,found]

theorem marked_tower_assembly_dp_cached_ENTIRE_parent_present
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerAssemblyCache) :
    markedTowerSourceMemoFind key (markedTowerAssemblyDPCached key cache).2.dptree=
      some (markedTowerAssemblyDPCached key cache).1 := by
  cases found : markedTowerSourceMemoFind key cache.dptree with
  | some table => simp only [markedTowerAssemblyDPCached,found]
  | none =>
    simp only [markedTowerAssemblyDPCached,found]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_assembly_dp_cached_ENTIRE_repeat
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerAssemblyCache) :
    let first := markedTowerAssemblyDPCached key cache
    markedTowerAssemblyDPCached key first.2=(first.1,first.2) :=
  marked_tower_assembly_dp_cached_ENTIRE_hit _ _ _ (marked_tower_assembly_dp_cached_ENTIRE_parent_present key cache)

/-- A pre-existing asm hit bypasses both loading and the DP, and returns its
    actual stored rows; its correctness is never inferred merely from a hit. -/
theorem marked_tower_assembly_raw_cached_ENTIRE_hit
    (loaded entries : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerAssemblyCache)
    (table : FiniteWeightedTable MarkedTowerAssemblyRawKey)
    (initialized : cache.asm=some entries) (found : markedTowerSourceMemoFind key entries=some table) :
    markedTowerAssemblyRawCached loaded key cache=(table,cache) := by
  simp only [markedTowerAssemblyRawCached,initialized,Option.getD_some,found]
  congr 1
  cases cache
  simp_all

theorem marked_tower_assembly_raw_cached_ENTIRE_parent_present
    (loaded : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerAssemblyCache) :
    ∃ entries,(markedTowerAssemblyRawCached loaded key cache).2.asm=some entries ∧
      markedTowerSourceMemoFind key entries=some (markedTowerAssemblyRawCached loaded key cache).1 := by
  cases found : markedTowerSourceMemoFind key (cache.asm.getD loaded) with
  | some table =>
    simp only [markedTowerAssemblyRawCached,found]
    exact ⟨cache.asm.getD loaded,rfl,found⟩
  | none =>
    simp only [markedTowerAssemblyRawCached,found]
    exact ⟨_,rfl,marked_tower_source_memo_ENTIRE_stored_find _ _ _⟩

theorem marked_tower_assembly_raw_cached_ENTIRE_repeat
    (loaded : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerAssemblyCache) :
    let first := markedTowerAssemblyRawCached loaded key cache
    markedTowerAssemblyRawCached loaded key first.2=(first.1,first.2) := by
  obtain ⟨entries,initialized,found⟩ := marked_tower_assembly_raw_cached_ENTIRE_parent_present loaded key cache
  exact marked_tower_assembly_raw_cached_ENTIRE_hit loaded entries key _ _ initialized found

/-- ALL native FULL keys, including zero coefficients and invalid numeric
    budgets, through cold recursive lvl/mapped/asm/dptree namespaces. -/
theorem marked_tower_level_assembly_cached_ENTIRE_cold_numeric_getter
    (size mu chi : Nat) (present : Bool) (wanted : LevelFiniteRefinedKey size chi) :
    weightedTableLookup (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi present
      ⟨[],[],markedTowerAssemblyColdCache⟩).1 (markedTowerLevelReducedDictionaryKey wanted)=
      (levelRefinedNativeReducedReturnCoefficient size mu chi present wanted : Int) := by
  exact marked_tower_level_raw_cached_source_ENTIRE_cold_numeric_getter MarkedTowerAssemblyCacheModels
    (markedTowerAssemblyCachedSource [])
    (marked_tower_assembly_cached_source_ENTIRE_callback [] (marked_tower_source_memo_ENTIRE_empty _))
    size mu chi present wanted markedTowerAssemblyColdCache marked_tower_assembly_ENTIRE_cold_models

/-- Exact original graph image at every unbounded raw key. -/
theorem marked_tower_level_assembly_cached_ENTIRE_cold_original_support
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (wanted : MarkedTowerLevelLiteralParentKey) :
    (0<weightedTableLookup (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource [])
      (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
      ⟨[],[],markedTowerAssemblyColdCache⟩).1 wanted) ↔
      ∃ graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret,
        markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted := by
  exact marked_tower_level_raw_cached_source_ENTIRE_cold_original_support MarkedTowerAssemblyCacheModels
    (markedTowerAssemblyCachedSource [])
    (marked_tower_assembly_cached_source_ENTIRE_callback [] (marked_tower_source_memo_ENTIRE_empty _))
    listing colors wanted markedTowerAssemblyColdCache marked_tower_assembly_ENTIRE_cold_models

/-- The same whole original graph count for EVERY implementation extension
    agreeing with the actual DP-backed callback on valid constructor inputs.
    No statement about invalid _FFDP inputs is needed or assumed. -/
theorem marked_tower_level_assembly_cached_ENTIRE_domain_original_graph
    (actual : List LevelSlotSignature → Nat → Bool → MarkedTowerAssemblyCache →
      FiniteWeightedTable (Nat × Nat × Bool) × MarkedTowerAssemblyCache)
    (validCalls : ∀ rows size present,bitValue present≤size → ∀ cache,
      actual rows size present cache=markedTowerAssemblyCachedSource [] rows size present cache)
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (wanted : MarkedTowerLevelLiteralParentKey) :
    weightedTableLookup (markedTowerLevelRawCachedSource actual (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
      ⟨[],[],markedTowerAssemblyColdCache⟩).1 wanted=
      (finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
        (fun graph => markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph=wanted)⟩ : Int) := by
  rw [marked_tower_level_raw_cached_source_ENTIRE_assembly_domain actual (markedTowerAssemblyCachedSource []) validCalls]
  exact marked_tower_level_assembly_cached_ENTIRE_cold_original_graph listing colors wanted

end ReducibleFlow.Formal

/- FR521: literal cold ordered M/M FULL, exact divmod, complete original graph
    fibers and all-budget native dictionary representation. -/
namespace ReducibleFlow.Formal
open Classical
universe u v

/-- The literal set(permutations(word)), including repeated tags and the
    unique empty word. Enumeration order is immaterial to dictionary updates. -/
noncomputable def markedTowerSourceWordPermutations {A : Type u} (word : List A) : List (List A) :=
  uniqueList (distinctWordCandidates word word.length)

theorem marked_tower_source_word_candidates_ENTIRE_sound {A : Type u}
    (n : Nat) (alphabet : List A) (size : alphabet.length=n) {word : List A}
    (member : word∈distinctWordCandidates alphabet n) : word.Perm alphabet := by
  induction n generalizing alphabet word with
  | zero =>
    have empty := List.length_eq_zero_iff.mp size
    have wordEmpty := List.mem_singleton.mp member
    rw [empty,wordEmpty]
  | succ n ih =>
    obtain ⟨a,visited,row⟩ := List.mem_flatMap.mp member
    obtain ⟨tail,inTail,same⟩ := List.mem_map.mp row
    have smaller : (alphabet.erase a).length=n := by
      rw [List.length_erase_of_mem visited,size]
      omega
    rw [←same]
    exact ((ih _ smaller inTail).cons a).trans (List.perm_cons_erase visited).symm

theorem marked_tower_source_word_permutations_ENTIRE_member {A : Type u}
    (word candidate : List A) : candidate∈markedTowerSourceWordPermutations word ↔ candidate.Perm word := by
  rw [markedTowerSourceWordPermutations,mem_uniqueList]
  exact ⟨marked_tower_source_word_candidates_ENTIRE_sound _ _ rfl,
    distinct_word_candidates_complete _ _ rfl candidate⟩

theorem marked_tower_source_word_permutations_ENTIRE_positive {A : Type u} (word : List A) :
    0<(markedTowerSourceWordPermutations word).length :=
  List.length_pos_of_mem ((marked_tower_source_word_permutations_ENTIRE_member word word).mpr (List.Perm.refl _))

noncomputable def markedTowerSourcePermutationListing {A : Type u} (word : List A) :
    FiniteListing {candidate : List A // candidate.Perm word} where
  elements := (markedTowerSourceWordPermutations word).attach.map (fun candidate =>
    ⟨candidate.val,(marked_tower_source_word_permutations_ENTIRE_member word candidate.val).mp candidate.property⟩)
  nodup := by
    have attached : (markedTowerSourceWordPermutations word).attach.Nodup := by
      have mapped : ((markedTowerSourceWordPermutations word).attach.map Subtype.val).Nodup := by
        simpa only [List.attach_map_subtype_val,markedTowerSourceWordPermutations] using uniqueList_nodup (distinctWordCandidates word word.length)
      exact List.Pairwise.of_map Subtype.val (fun _ _ different same => different (congrArg Subtype.val same)) mapped
    apply nodup_map_on attached
    intro a _ b _ same
    exact Subtype.ext (congrArg (fun c : {candidate : List A // candidate.Perm word} => c.val) same)
  complete := by
    intro candidate
    have member := (marked_tower_source_word_permutations_ENTIRE_member word candidate.val).mpr candidate.property
    exact List.mem_map.mpr ⟨⟨candidate.val,member⟩,by simp,rfl⟩

/-- Mapping an injectively encoded alphabet keeps exactly the distinct
    permutations, with both word maps and no factorial proxy. -/
noncomputable def markedTowerSourcePermutationMapLabels {A : Type u} {B : Type v}
    (word : List A) (encode : A → B) (decode : B → A)
    (inverse : ∀ a,decode (encode a)=a) :
    LabelIso {candidate : List A // candidate.Perm word}
      {candidate : List B // candidate.Perm (word.map encode)} where
  forward := fun candidate => ⟨candidate.val.map encode,candidate.property.map encode⟩
  backward := fun candidate => ⟨candidate.val.map decode,by
    have mapped := candidate.property.map decode
    have restored : (word.map encode).map decode=word := by
      rw [List.map_map]
      exact (List.map_congr_left (fun a _ => inverse a)).trans (List.map_id word)
    rw [restored] at mapped
    exact mapped⟩
  left_inverse := by
    intro candidate
    apply Subtype.ext
    change (candidate.val.map encode).map decode=candidate.val
    rw [List.map_map]
    exact (List.map_congr_left (fun a _ => inverse a)).trans (List.map_id candidate.val)
  right_inverse := by
    intro candidate
    apply Subtype.ext
    change (candidate.val.map decode).map encode=candidate.val
    rw [List.map_map]
    calc
      _ = candidate.val.map id := List.map_congr_left (by
        intro b member
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp (candidate.property.mem_iff.mp member)
        exact congrArg encode (inverse a))
      _ = candidate.val := List.map_id _

theorem marked_tower_source_word_permutations_ENTIRE_map_length {A : Type u} {B : Type v}
    (word : List A) (encode : A → B) (decode : B → A) (inverse : ∀ a,decode (encode a)=a) :
    (markedTowerSourceWordPermutations (word.map encode)).length=
      (markedTowerSourceWordPermutations word).length := by
  let labels := markedTowerSourcePermutationMapLabels word encode decode inverse
  have counted := bijection_listing_length (markedTowerSourcePermutationListing word)
    (markedTowerSourcePermutationListing (word.map encode))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  simpa only [markedTowerSourcePermutationListing,List.length_map,List.length_attach] using counted.symm

theorem marked_tower_child_word_ENTIRE_histogram_count {bound chi : Nat}
    (word : LevelChildDegreeWord bound chi) (tag : LevelBoundedDegreeShot bound) :
    levelChildDegreeWordHistogram word tag=(List.ofFn word).count tag := by
  have counted := List.countP_map (p := fun s => decide (s=tag)) (f := word) (l := (finListing chi).elements)
  have predicates : (fun s : LevelBoundedDegreeShot bound => s==tag)=(fun s => decide (s=tag)) := by
    funext s
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,decide_eq_true_eq])
  simpa only [levelChildDegreeWordHistogram,List.count_eq_countP,predicates,List.countP_eq_length_filter,
    finListing,List.finRange,List.map_ofFn,Function.comp_def] using counted.symm

noncomputable def markedTowerChildWordPermutationLabels {bound chi : Nat}
    (word : LevelChildDegreeWord bound chi) :
    LabelIso {candidate : LevelChildDegreeWord bound chi // levelChildDegreeWordHistogramCheck candidate word=true}
      {candidate : List (LevelBoundedDegreeShot bound) // candidate.Perm (List.ofFn word)} where
  forward := fun candidate => ⟨List.ofFn candidate.val,List.perm_iff_count.mpr (fun tag => by
    rw [←marked_tower_child_word_ENTIRE_histogram_count,←marked_tower_child_word_ENTIRE_histogram_count]
    exact (level_child_degree_word_histogram_check candidate.val word).mp candidate.property tag)⟩
  backward := fun candidate =>
    let size : candidate.val.length=chi := candidate.property.length_eq.trans List.length_ofFn
    ⟨fun i => candidate.val[i.val]'(by rw [size]; exact i.isLt),by
      apply (level_child_degree_word_histogram_check _ word).mpr
      intro tag
      rw [marked_tower_child_word_ENTIRE_histogram_count,marked_tower_child_word_ENTIRE_histogram_count]
      have original : List.ofFn (fun i : Fin chi => candidate.val[i.val]'(by rw [size]; exact i.isLt))=candidate.val := by
        apply List.ext_getElem
        · simp only [List.length_ofFn]; exact size.symm
        · intro i hi hj
          simp only [List.getElem_ofFn]
      rw [original]
      exact candidate.property.count_eq tag⟩
  left_inverse := by
    intro candidate
    apply Subtype.ext
    funext i
    simp only [List.getElem_ofFn]
  right_inverse := by
    intro candidate
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [List.length_ofFn]; exact (candidate.property.length_eq.trans List.length_ofFn).symm
    · intro i hi hj
      simp only [List.getElem_ofFn]

theorem marked_tower_source_word_permutations_ENTIRE_native_multiplicity {bound chi : Nat}
    (word : LevelChildDegreeWord bound chi) :
    (markedTowerSourceWordPermutations (List.ofFn word)).length=levelChildDegreeWordMultiplicity word := by
  let labels := markedTowerChildWordPermutationLabels word
  have counted := bijection_listing_length
    (subtypeListing (levelChildDegreeWordListing bound chi) (fun candidate => levelChildDegreeWordHistogramCheck candidate word=true))
    (markedTowerSourcePermutationListing (List.ofFn word))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  simpa only [markedTowerSourcePermutationListing,List.length_map,List.length_attach,
    level_child_degree_word_multiplicity_count] using counted.symm

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

def markedTowerChildWordRawTag {bound : Nat} (tag : LevelBoundedDegreeShot bound) : Nat×Bool := (tag.1.val,tag.2)
def markedTowerChildWordBoundedTag (bound : Nat) (tag : Nat×Bool) : LevelBoundedDegreeShot bound :=
  (⟨min tag.1 bound,by omega⟩,tag.2)
theorem marked_tower_child_word_tag_ENTIRE_inverse {bound : Nat} (tag : LevelBoundedDegreeShot bound) :
    markedTowerChildWordBoundedTag bound (markedTowerChildWordRawTag tag)=tag := by
  apply Prod.ext
  · apply Fin.ext
    exact Nat.min_eq_left (Nat.le_of_lt_succ tag.1.isLt)
  · rfl

def markedTowerChildWordRaw {bound chi : Nat} (word : LevelChildDegreeWord bound chi) : List (Nat×Bool) :=
  (List.ofFn word).map markedTowerChildWordRawTag

theorem marked_tower_child_word_raw_ENTIRE_permutation {bound chi : Nat}
    (first second : LevelChildDegreeWord bound chi) :
    (markedTowerChildWordRaw first).Perm (markedTowerChildWordRaw second) ↔
      ∀ tag,levelChildDegreeWordHistogram first tag=levelChildDegreeWordHistogram second tag := by
  constructor
  · intro perm tag
    have decoded := perm.map (markedTowerChildWordBoundedTag bound)
    have restored : ∀ word : LevelChildDegreeWord bound chi,
        (markedTowerChildWordRaw word).map (markedTowerChildWordBoundedTag bound)=List.ofFn word := by
      intro word
      rw [markedTowerChildWordRaw,List.map_map]
      exact (List.map_congr_left (fun a _ => marked_tower_child_word_tag_ENTIRE_inverse a)).trans (List.map_id _)
    rw [restored,restored] at decoded
    rw [marked_tower_child_word_ENTIRE_histogram_count,marked_tower_child_word_ENTIRE_histogram_count]
    exact decoded.count_eq tag
  · intro same
    exact (List.perm_iff_count.mpr (fun tag => by
      rw [←marked_tower_child_word_ENTIRE_histogram_count,←marked_tower_child_word_ENTIRE_histogram_count]
      exact same tag)).map markedTowerChildWordRawTag

theorem marked_tower_child_word_raw_ENTIRE_permutation_count {bound chi : Nat}
    (word : LevelChildDegreeWord bound chi) :
    (markedTowerSourceWordPermutations (markedTowerChildWordRaw word)).length=levelChildDegreeWordMultiplicity word :=
  (marked_tower_source_word_permutations_ENTIRE_map_length _ markedTowerChildWordRawTag
    (markedTowerChildWordBoundedTag bound) marked_tower_child_word_tag_ENTIRE_inverse).trans
      (marked_tower_source_word_permutations_ENTIRE_native_multiplicity word)

theorem marked_tower_native_named_ENTIRE_histogram_invariant {bound mu chi : Nat} (present : Bool)
    (first second : LevelChildDegreeWord bound chi)
    (same : ∀ tag,levelChildDegreeWordHistogram first tag=levelChildDegreeWordHistogram second tag) (q : Nat) :
    levelRefinedNativeNamedChildCoefficient bound mu chi present first q=
      levelRefinedNativeNamedChildCoefficient bound mu chi present second q := by
  have hist : levelChildDegreeWordHistogram first=levelChildDegreeWordHistogram second := funext same
  have mult : levelChildDegreeWordMultiplicity first=levelChildDegreeWordMultiplicity second := by
    unfold levelChildDegreeWordMultiplicity
    congr 1
    apply List.filter_congr
    intro candidate _
    apply Bool.eq_iff_iff.mpr
    simp only [level_child_degree_word_histogram_check]
    rw [hist]
  unfold levelRefinedNativeNamedChildCoefficient
  rw [hist,mult]

theorem marked_tower_native_M_ENTIRE_permutation_invariant {bound mu chi : Nat}
    (first second : LevelChildDegreeWord bound chi)
    (perm : (markedTowerChildWordRaw first).Perm (markedTowerChildWordRaw second)) (q : Nat) :
    levelTowerReturnNativeCoefficient bound chi mu first q=levelTowerReturnNativeCoefficient bound chi mu second q := by
  have same := (marked_tower_child_word_raw_ENTIRE_permutation first second).mp perm
  let labels := levelChildDegreeWordLabels first second same
  have get : ∀ i,second (labels.forward i)=first i := level_child_degree_word_labels_forward first second same
  have supports : LevelChildWordLiftReturnSupport first ↔ LevelChildWordLiftReturnSupport second := by
    constructor
    · intro valid i
      have tagged := get (labels.backward i)
      rw [labels.right_inverse] at tagged
      rw [tagged]
      exact valid _
    · intro valid i
      rw [←get i]
      exact valid _
  have shots : levelChildDegreeWordShots first=levelChildDegreeWordShots second := by
    rw [level_child_degree_word_histogram_shots,level_child_degree_word_histogram_shots]
    exact congrArg (fun f => ((levelBoundedDegreeShotListing bound).elements.map (fun t => f t*bitValue t.2)).sum) (funext same)
  unfold levelTowerReturnNativeCoefficient levelNativeNamedReturnCoordinateCoefficient
  simp only [ite_true,shots]
  by_cases valid : LevelChildWordLiftReturnSupport first
  · have other := supports.mp valid
    rw [level_native_nonreturn_named_child_supported _ _ _ _ _ _ valid,
      level_native_nonreturn_named_child_supported _ _ _ _ _ _ other]
    apply marked_tower_native_named_ENTIRE_histogram_invariant
    intro tag
    have fullget : ∀ i,levelChildWordWithReturn second other (labels.forward i)=levelChildWordWithReturn first valid i := by
      intro i
      apply Prod.ext
      · apply Fin.ext
        change (second (labels.forward i)).1.val+bitValue (second (labels.forward i)).2=
          (first i).1.val+bitValue (first i).2
        rw [get]
      · change (second (labels.forward i)).2=(first i).2
        exact congrArg Prod.snd (get i)
    have reordered := (relabeling_word_permutation (finListing chi) labels).map (levelChildWordWithReturn second other)
    have words : ((finListing chi).elements.map (fun i => levelChildWordWithReturn second other (labels.forward i)))=
        ((finListing chi).elements.map (levelChildWordWithReturn first valid)) :=
      List.map_congr_left (fun i _ => fullget i)
    simp only [List.map_map,Function.comp_def] at reordered
    rw [words] at reordered
    have count := reordered.count_eq tag
    simpa only [finListing,List.finRange,List.map_ofFn,Function.comp_def,
      ←marked_tower_child_word_ENTIRE_histogram_count] using count
  · have other : ¬LevelChildWordLiftReturnSupport second := fun h => valid (supports.mpr h)
    rw [level_native_nonreturn_named_child_unsupported _ _ _ _ _ _ valid,
      level_native_nonreturn_named_child_unsupported _ _ _ _ _ _ other]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

def markedTowerSourceMSortedKey (key : MarkedTowerNativeMKey) : MarkedTowerNativeMKey :=
  (key.1,key.2.mergeSort markedTowerLevelRawChildLE)

def markedTowerSourceMAccumulatorKey (key : MarkedTowerLevelLiteralParentKey) : MarkedTowerNativeMKey :=
  (key.2.2.2+bitValue key.2.1,key.2.2.1)

noncomputable def markedTowerSourceMAccumulator (table : FiniteWeightedTable MarkedTowerLevelLiteralParentKey) :
    FiniteWeightedTable MarkedTowerNativeMKey :=
  weightedTableCoalesce (weightedTablePushforward markedTowerSourceMAccumulatorKey table)

theorem marked_tower_child_word_raw_ENTIRE_count {bound chi : Nat}
    (word : LevelChildDegreeWord bound chi) (tag : Nat×Bool) :
    (markedTowerChildWordRaw word).count tag=
      selectionSize (finListing chi).elements (fun i => markedTowerChildWordRawTag (word i)=tag) := by
  have counted := List.countP_map (p := fun s => decide (s=tag))
    (f := fun i => markedTowerChildWordRawTag (word i)) (l := (finListing chi).elements)
  have predicates : (fun s : Nat×Bool => s==tag)=(fun s => decide (s=tag)) := by
    funext s
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,decide_eq_true_eq])
  have first : (markedTowerChildWordRaw word).count tag=
      ((finListing chi).elements.filter (fun i => decide (markedTowerChildWordRawTag (word i)=tag))).length := by
    simpa only [markedTowerChildWordRaw,List.count_eq_countP,predicates,List.countP_eq_length_filter,
      finListing,List.finRange,List.map_ofFn,Function.comp_def] using counted
  refine first.trans ?_
  unfold selectionSize
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])


section Physical
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors in
theorem marked_tower_original_M_ENTIRE_raw_named_coordinate
    (graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret) :
    markedTowerSourceMAccumulatorKey (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph)=
      markedTowerSourceMSortedKey (markedTowerNativeMKey (levelActualNamedReturnCoordinateInputKey listing indexing true graph)) := by
  let named := levelActualNamedReturnCoordinateInputKey listing indexing true graph
  let raw := markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph
  have getters := marked_tower_level_actual_reduced_dictionary_ENTIRE_getters listing colors graph
  have word : raw.2.2.1=(markedTowerChildWordRaw named.1).mergeSort markedTowerLevelRawChildLE := by
    apply marked_tower_level_raw_child_words_ENTIRE_equal
    · exact marked_tower_level_literal_child_word_ENTIRE_sorted _
    · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive
        marked_tower_level_raw_child_order_ENTIRE_total _
    · intro tag
      rw [getters.2.1 tag,(List.mergeSort_perm _ _).count_eq tag,
        marked_tower_child_word_raw_ENTIRE_count]
      let physical := fun v : V => (levelActualNonReturnDegree listing graph.val ret v,levelActualReturnShot graph.val ret v)=tag
      have relabeled := selection_size_marked_relabel (finListing (selectionSize listing.elements children))
        (subtypeListing listing children) indexing
        (fun i => markedTowerChildWordRawTag (named.1 i)=tag) (fun v => physical v.val)
        (fun i => by
          change (levelActualNonReturnDegree listing graph.val ret (indexing.forward i).val,
            levelActualReturnShot graph.val ret (indexing.forward i).val)=tag ↔
              ((named.1 i).1.val,(named.1 i).2)=tag
          rw [←level_actual_named_return_coordinate_child_getters listing indexing true graph i])
      have restricted := contained_selection_size listing (S := children) (P := fun v => children v ∧ physical v) (fun _ selected => selected.1)
      have predicates : subsetRestriction children (fun v => children v ∧ physical v)=(fun v : {v : V // children v} => physical v.val) := by
        funext v
        exact propext ⟨fun selected => selected.2,fun selected => ⟨v.property,selected⟩⟩
      rw [predicates] at restricted
      exact (relabeled.trans restricted).symm
  apply Prod.ext
  · change raw.2.2.2+bitValue raw.2.1=named.2.val
    have entry : raw.2.1=levelActualReturnShot graph.val ret h := congrArg Prod.snd getters.1
    have returned : named.2.val=levelActualHardReturnInDegree listing children graph.val ret :=
      level_actual_named_return_coordinate_return_getter listing indexing true graph
    rw [getters.2.2,entry,returned]
    exact (level_actual_hard_reduced_return_partition listing h children
      (fun selected => colors.childNonroot h selected rfl) graph.val ret).symm
  · change raw.2.2.1=((finListing _).elements.map (fun child => ((named.1 child).1.val,(named.1 child).2))).mergeSort _
    simpa only [markedTowerChildWordRaw,finListing,List.finRange,List.map_ofFn,Function.comp_def,
      markedTowerChildWordRawTag] using word

include colors in
/-- The actual cold level recursion and literal M aggregation retain every
    original named graph and every signed observation of its sorted key. -/
theorem marked_tower_level_cold_M_accumulator_ENTIRE_original_observation
    (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
        ⟨[],[],markedTowerAssemblyColdCache⟩).1) observe=
      ((levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret).elements.map (fun graph =>
        observe (markedTowerSourceMSortedKey (markedTowerNativeMKey
          (levelActualNamedReturnCoordinateInputKey listing indexing true graph))))).sum := by
  rw [markedTowerSourceMAccumulator,weighted_table_coalesce_observation,weighted_table_pushforward_observation]
  have run := marked_tower_level_assembly_cached_ENTIRE_cold_dictionary
    (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
  rw [weighted_table_lookup_observation_ext _ _ run.1.2.1,
    marked_tower_level_reduced_dictionary_ENTIRE_original_graph_observation listing colors]
  exact congrArg List.sum (List.map_congr_left (fun graph _ =>
    congrArg observe (marked_tower_original_M_ENTIRE_raw_named_coordinate listing colors indexing graph)))

include colors indexing in
theorem marked_tower_level_cold_M_accumulator_ENTIRE_native_observation
    (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome
        ⟨[],[],markedTowerAssemblyColdCache⟩).1) observe=
      ((levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)).elements.map
        (fun key => (levelNativeNamedReturnCoordinateCoefficient (listing.elements.length-1)
          (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome true key.1 key.2.val : Int)*
            observe (markedTowerSourceMSortedKey (markedTowerNativeMKey key)))).sum := by
  rw [marked_tower_level_cold_M_accumulator_ENTIRE_original_observation listing colors indexing]
  have grouped := weighted_tag_grouping_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret).elements
    (levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children))
    (levelActualNamedReturnCoordinateInputKey listing indexing true) (fun _ => (1 : Int))
    (fun key => observe (markedTowerSourceMSortedKey (markedTowerNativeMKey key)))
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  apply congrArg (fun n : Int => n*observe (markedTowerSourceMSortedKey (markedTowerNativeMKey key)))
  have fiber := weighted_subtype_sum_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
    (fun graph => levelActualNamedReturnCoordinateInputKey listing indexing true graph=key) (fun _ => (1 : Int))
  have constant := finite_listing_ones_integer
    (subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) ret)
      (fun graph => levelActualNamedReturnCoordinateInputKey listing indexing true graph=key))
  have cardinal := level_named_return_coordinate_fiber_native_count listing colors indexing true key
  apply Eq.trans _ (fiber.symm.trans (constant.trans (congrArg (fun n : Nat => (n : Int)) cardinal)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases same : levelActualNamedReturnCoordinateInputKey listing indexing true graph=key
  · simp only [ite_eq_left same]
  · simp only [ite_eq_right same]

end Physical
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_source_child_sort_ENTIRE_permutation (first second : List (Nat×Bool)) :
    first.mergeSort markedTowerLevelRawChildLE=second.mergeSort markedTowerLevelRawChildLE ↔ first.Perm second := by
  constructor
  · intro same
    exact (List.mergeSort_perm first _).symm.trans (same ▸ List.mergeSort_perm second _)
  · intro perm
    apply marked_tower_level_raw_child_words_ENTIRE_equal
    · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive
        marked_tower_level_raw_child_order_ENTIRE_total _
    · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive
        marked_tower_level_raw_child_order_ENTIRE_total _
    · intro tag
      rw [(List.mergeSort_perm _ _).count_eq,(List.mergeSort_perm _ _).count_eq]
      exact perm.count_eq tag

theorem marked_tower_native_M_key_ENTIRE_raw {bound chi : Nat}
    (key : LevelChildDegreeWord bound chi × Fin (bound+1)) :
    markedTowerNativeMKey key=(key.2.val,markedTowerChildWordRaw key.1) := by
  simp only [markedTowerNativeMKey,markedTowerChildWordRaw,markedTowerChildWordRawTag,
    finListing,List.finRange,List.map_ofFn,Function.comp_def]

theorem marked_tower_native_M_ENTIRE_sorted_group (bound mu chi : Nat)
    (word : LevelChildDegreeWord bound chi) (q : Fin (bound+1)) :
    ((levelReturnNativeNamedKeyListing bound chi).elements.map (fun key =>
      (levelTowerReturnNativeCoefficient bound chi mu key.1 key.2.val : Int)*
        (if markedTowerSourceMSortedKey (markedTowerNativeMKey key)=
          markedTowerSourceMSortedKey (markedTowerNativeMKey (word,q)) then 1 else 0))).sum=
      ((markedTowerSourceWordPermutations (markedTowerChildWordRaw word)).length : Int)*
        (levelTowerReturnNativeCoefficient bound chi mu word q.val : Int) := by
  rw [levelReturnNativeNamedKeyListing,weighted_product_sum_integer]
  have each : ∀ candidate : LevelChildDegreeWord bound chi,
      ((finListing (bound+1)).elements.map (fun r =>
        (levelTowerReturnNativeCoefficient bound chi mu candidate r.val : Int)*
          (if markedTowerSourceMSortedKey (markedTowerNativeMKey (candidate,r))=
            markedTowerSourceMSortedKey (markedTowerNativeMKey (word,q)) then 1 else 0))).sum=
      if levelChildDegreeWordHistogramCheck candidate word=true then
        (levelTowerReturnNativeCoefficient bound chi mu word q.val : Int) else 0 := by
    intro candidate
    have point : ∀ r : Fin (bound+1),
        (levelTowerReturnNativeCoefficient bound chi mu candidate r.val : Int)*
          (if markedTowerSourceMSortedKey (markedTowerNativeMKey (candidate,r))=
            markedTowerSourceMSortedKey (markedTowerNativeMKey (word,q)) then 1 else 0)=
        if r=q then
          (if levelChildDegreeWordHistogramCheck candidate word=true then
            (levelTowerReturnNativeCoefficient bound chi mu word q.val : Int) else 0) else 0 := by
      intro r
      rw [marked_tower_native_M_key_ENTIRE_raw,marked_tower_native_M_key_ENTIRE_raw]
      simp only [markedTowerSourceMSortedKey,Prod.mk.injEq,Fin.val_inj,
        marked_tower_source_child_sort_ENTIRE_permutation]
      by_cases same : r=q
      · subst r
        by_cases perm : (markedTowerChildWordRaw candidate).Perm (markedTowerChildWordRaw word)
        · have hist := (level_child_degree_word_histogram_check candidate word).mpr
            ((marked_tower_child_word_raw_ENTIRE_permutation candidate word).mp perm)
          simp only [true_and,perm,ite_eq_left,Int.mul_one,hist]
          exact congrArg (fun n : Nat => (n : Int))
            (marked_tower_native_M_ENTIRE_permutation_invariant candidate word perm _)
        · have hist : ¬levelChildDegreeWordHistogramCheck candidate word=true := fun h => perm
            ((marked_tower_child_word_raw_ENTIRE_permutation candidate word).mpr
              ((level_child_degree_word_histogram_check candidate word).mp h))
          simp [perm,hist]
      · simp [same]
    rw [congrArg List.sum (List.map_congr_left (fun r _ => point r))]
    exact sum_map_single_integer (finListing (bound+1)).nodup q ((finListing (bound+1)).complete q) _
  rw [congrArg List.sum (List.map_congr_left (fun candidate _ => each candidate))]
  rw [sum_map_indicator_filter_integer,marked_tower_child_word_raw_ENTIRE_permutation_count]
  apply congrArg (fun n : Nat => (n : Int)*(levelTowerReturnNativeCoefficient bound chi mu word q.val : Int))
  unfold levelChildDegreeWordMultiplicity
  apply congrArg List.length
  apply List.filter_congr
  intro candidate _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_source_word_permutations_ENTIRE_permutation_length {A : Type u}
    {first second : List A} (perm : first.Perm second) :
    (markedTowerSourceWordPermutations first).length=(markedTowerSourceWordPermutations second).length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (uniqueList_nodup _) (uniqueList_nodup _)).mpr
  intro candidate
  change candidate∈markedTowerSourceWordPermutations first ↔ candidate∈markedTowerSourceWordPermutations second
  rw [marked_tower_source_word_permutations_ENTIRE_member,marked_tower_source_word_permutations_ENTIRE_member]
  exact ⟨fun p => p.trans perm,fun p => p.trans perm.symm⟩

/-- Actual M dictionary expansion: one quotient per distinct literal word,
    followed by additive dictionary updates. -/
noncomputable def markedTowerSourceMExpand (acc : FiniteWeightedTable MarkedTowerNativeMKey) :
    FiniteWeightedTable MarkedTowerNativeMKey :=
  weightedTableCoalesce (acc.flatMap (fun row =>
    (markedTowerSourceWordPermutations row.1.2).map (fun word =>
      ((row.1.1,word),row.2/(markedTowerSourceWordPermutations row.1.2).length))))

theorem marked_tower_source_M_expand_ENTIRE_lookup (acc : FiniteWeightedTable MarkedTowerNativeMKey)
    (unique : (acc.map Prod.fst).Nodup)
    (sorted : ∀ row ∈ acc,row.1.2.mergeSort markedTowerLevelRawChildLE=row.1.2)
    (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerSourceMExpand acc) wanted=
      weightedTableLookup acc (markedTowerSourceMSortedKey wanted)/
        (markedTowerSourceWordPermutations wanted.2).length := by
  rw [markedTowerSourceMExpand]
  change weightedTableObservation (weightedTableCoalesce _) _=_
  rw [weighted_table_coalesce_observation]
  change weightedTableLookup (acc.flatMap _) wanted=_
  rw [marked_tower_source_table_ENTIRE_flatMap_lookup]
  have rowLookup : ∀ row ∈ acc,
      weightedTableLookup ((markedTowerSourceWordPermutations row.1.2).map (fun word =>
        ((row.1.1,word),row.2/(markedTowerSourceWordPermutations row.1.2).length))) wanted=
      (row.2/(markedTowerSourceWordPermutations wanted.2).length)*
        (if row.1=markedTowerSourceMSortedKey wanted then 1 else 0) := by
    intro row inside
    by_cases same : row.1=markedTowerSourceMSortedKey wanted
    · have coordinates := congrArg (fun k : MarkedTowerNativeMKey => k.1) same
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
            have coordinate := congrArg (fun k : MarkedTowerNativeMKey => k.1) pair
            exact coordinate
          · exact (sorted row inside).symm.trans second
        simp only [ite_eq_right different,Int.mul_zero]
      rw [congrArg List.sum (List.map_congr_left zero),sum_map_zero_integer]
  rw [congrArg List.sum (List.map_congr_left rowLookup)]
  have mapped := marked_tower_source_table_ENTIRE_map_weights_lookup acc unique
    (fun v => v/(markedTowerSourceWordPermutations wanted.2).length) (Int.zero_ediv _) (markedTowerSourceMSortedKey wanted)
  unfold weightedTableLookup weightedTableObservation at mapped
  simp only [List.map_map,Function.comp_def] at mapped
  exact mapped

section PhysicalM
variable {V : Type u} {h r : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors indexing in
theorem marked_tower_level_cold_M_ENTIRE_group_multiplicity
    (word : LevelChildDegreeWord (listing.elements.length-1) (selectionSize listing.elements children))
    (q : Fin (listing.elements.length-1+1)) :
    weightedTableLookup (markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) true
        ⟨[],[],markedTowerAssemblyColdCache⟩).1)
      (markedTowerSourceMSortedKey (markedTowerNativeMKey (word,q)))=
      ((markedTowerSourceWordPermutations (markedTowerChildWordRaw word)).length : Int)*
        (levelTowerReturnNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word q.val : Int) := by
  have observed := marked_tower_level_cold_M_accumulator_ENTIRE_native_observation listing colors indexing
    (fun key => if key=markedTowerSourceMSortedKey (markedTowerNativeMKey (word,q)) then 1 else 0)
  exact observed.trans (marked_tower_native_M_ENTIRE_sorted_group _ _ _ word q)

include colors indexing in
theorem marked_tower_level_cold_M_ENTIRE_group_divmod
    (word : LevelChildDegreeWord (listing.elements.length-1) (selectionSize listing.elements children))
    (q : Fin (listing.elements.length-1+1)) :
    let value := weightedTableLookup (markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) true
        ⟨[],[],markedTowerAssemblyColdCache⟩).1)
      (markedTowerSourceMSortedKey (markedTowerNativeMKey (word,q)))
    let count : Int := (markedTowerSourceWordPermutations (markedTowerChildWordRaw word)).length
    value/count=(levelTowerReturnNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements children)
      (selectionSize listing.elements marks) word q.val : Int) ∧ value%count=0 := by
  dsimp only
  rw [marked_tower_level_cold_M_ENTIRE_group_multiplicity listing colors indexing]
  have nonzero : ((markedTowerSourceWordPermutations (markedTowerChildWordRaw word)).length : Int)≠0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (marked_tower_source_word_permutations_ENTIRE_positive _))
  exact ⟨Int.mul_ediv_cancel_left _ nonzero,Int.mul_emod_right _ _⟩

end PhysicalM
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerSourceMCold (size mu chi : Nat) : FiniteWeightedTable MarkedTowerNativeMKey :=
  markedTowerSourceMExpand (markedTowerSourceMAccumulator
    (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi true
      ⟨[],[],markedTowerAssemblyColdCache⟩).1)

theorem marked_tower_child_word_raw_ENTIRE_injective {bound chi : Nat}
    (first second : LevelChildDegreeWord bound chi)
    (same : markedTowerChildWordRaw first=markedTowerChildWordRaw second) : first=second := by
  have decoded := congrArg (List.map (markedTowerChildWordBoundedTag bound)) same
  have restored : ∀ word : LevelChildDegreeWord bound chi,
      (markedTowerChildWordRaw word).map (markedTowerChildWordBoundedTag bound)=List.ofFn word := by
    intro word
    rw [markedTowerChildWordRaw,List.map_map]
    exact (List.map_congr_left (fun a _ => marked_tower_child_word_tag_ENTIRE_inverse a)).trans (List.map_id _)
  rw [restored,restored] at decoded
  funext i
  have value := congrArg (fun xs => xs[i.val]?) decoded
  simpa [List.getElem?_ofFn,i.isLt] using value

theorem marked_tower_native_M_key_ENTIRE_injective {bound chi : Nat}
    (first second : LevelChildDegreeWord bound chi × Fin (bound+1))
    (same : markedTowerNativeMKey first=markedTowerNativeMKey second) : first=second := by
  rw [marked_tower_native_M_key_ENTIRE_raw,marked_tower_native_M_key_ENTIRE_raw] at same
  apply Prod.ext
  · exact marked_tower_child_word_raw_ENTIRE_injective _ _ (congrArg Prod.snd same)
  · apply Fin.ext
    have values := congrArg Prod.fst same
    exact values

theorem marked_tower_child_word_raw_ENTIRE_permutation_image {bound chi : Nat}
    (word : LevelChildDegreeWord bound chi) (raw : List (Nat×Bool))
    (perm : raw.Perm (markedTowerChildWordRaw word)) :
    ∃ candidate : LevelChildDegreeWord bound chi,markedTowerChildWordRaw candidate=raw := by
  let encoded := markedTowerSourcePermutationMapLabels (List.ofFn word) markedTowerChildWordRawTag
    (markedTowerChildWordBoundedTag bound) marked_tower_child_word_tag_ENTIRE_inverse
  let typed := markedTowerChildWordPermutationLabels word
  let named := typed.backward (encoded.backward ⟨raw,perm⟩)
  refine ⟨named.val,?_⟩
  have first := typed.right_inverse (encoded.backward ⟨raw,perm⟩)
  have second := encoded.right_inverse ⟨raw,perm⟩
  have firstWords := congrArg Subtype.val first
  have secondWords := congrArg Subtype.val second
  change ((List.ofFn named.val).map markedTowerChildWordRawTag)=raw
  exact (congrArg (List.map markedTowerChildWordRawTag) firstWords).trans secondWords

/-- Complete native image survives expansion; it is derived from the actual
    accumulator image and not assumed for the source domain. -/
theorem marked_tower_source_M_expand_ENTIRE_key_image {bound chi : Nat}
    (acc : FiniteWeightedTable MarkedTowerNativeMKey)
    (image : ∀ row ∈ acc,∃ key : LevelChildDegreeWord bound chi × Fin (bound+1),
      markedTowerSourceMSortedKey (markedTowerNativeMKey key)=row.1) :
    ∀ row ∈ markedTowerSourceMExpand acc,
      ∃ key : LevelChildDegreeWord bound chi × Fin (bound+1),markedTowerNativeMKey key=row.1 := by
  unfold markedTowerSourceMExpand
  apply weighted_table_coalesce_key_property (fun raw => ∃ key : LevelChildDegreeWord bound chi × Fin (bound+1),markedTowerNativeMKey key=raw)
  intro row inside
  obtain ⟨source,member,emitted⟩ := List.mem_flatMap.mp inside
  obtain ⟨raw,permuted,rfl⟩ := List.mem_map.mp emitted
  obtain ⟨key,keyEq⟩ := image source member
  have keyWords := congrArg Prod.snd keyEq
  rw [marked_tower_native_M_key_ENTIRE_raw] at keyWords
  have perm := (marked_tower_source_word_permutations_ENTIRE_member source.1.2 raw).mp permuted
  have original : raw.Perm (markedTowerChildWordRaw key.1) :=
    perm.trans (keyWords ▸ List.mergeSort_perm (markedTowerChildWordRaw key.1) _)
  obtain ⟨candidate,equal⟩ := marked_tower_child_word_raw_ENTIRE_permutation_image key.1 raw original
  refine ⟨(candidate,key.2),?_⟩
  rw [marked_tower_native_M_key_ENTIRE_raw,equal]
  apply Prod.ext
  · have coords := congrArg Prod.fst keyEq
    exact coords
  · rfl

section PhysicalM
variable {V : Type u} {h r : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors indexing in
theorem marked_tower_level_cold_M_accumulator_ENTIRE_image :
    ∀ row ∈ markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) true
        ⟨[],[],markedTowerAssemblyColdCache⟩).1,
      ∃ key : LevelChildDegreeWord (listing.elements.length-1) (selectionSize listing.elements children) ×
        Fin (listing.elements.length-1+1),markedTowerSourceMSortedKey (markedTowerNativeMKey key)=row.1 := by
  unfold markedTowerSourceMAccumulator
  apply weighted_table_coalesce_key_property (fun raw =>
    ∃ key : LevelChildDegreeWord (listing.elements.length-1) (selectionSize listing.elements children) ×
      Fin (listing.elements.length-1+1),markedTowerSourceMSortedKey (markedTowerNativeMKey key)=raw)
  apply weighted_table_pushforward_key_property
  intro row inside
  have correct := (marked_tower_level_assembly_cached_ENTIRE_cold_dictionary
    (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) true).1
  have coefficient := marked_tower_source_table_ENTIRE_entry_lookup _ correct.2.2 row inside
  have positive : 0<weightedTableLookup (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource [])
      (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) true
      ⟨[],[],markedTowerAssemblyColdCache⟩).1 row.1 := by
    rw [coefficient]
    exact correct.1 row inside
  obtain ⟨graph,equal⟩ := (marked_tower_level_assembly_cached_ENTIRE_cold_original_support listing colors row.1).mp positive
  refine ⟨levelActualNamedReturnCoordinateInputKey listing indexing true graph,?_⟩
  have coordinates := marked_tower_original_M_ENTIRE_raw_named_coordinate listing colors indexing graph
  rw [equal] at coordinates
  exact coordinates.symm

include colors indexing in
theorem marked_tower_level_cold_M_ENTIRE_native_getter
    (key : LevelChildDegreeWord (listing.elements.length-1) (selectionSize listing.elements children) ×
      Fin (listing.elements.length-1+1)) :
    weightedTableLookup (markedTowerSourceMCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) (markedTowerNativeMKey key)=
      (levelTowerReturnNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements children)
        (selectionSize listing.elements marks) key.1 key.2.val : Int) := by
  unfold markedTowerSourceMCold
  have unique : ((markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) true
        ⟨[],[],markedTowerAssemblyColdCache⟩).1).map Prod.fst).Nodup :=
    marked_tower_source_table_coalesce_ENTIRE_unique _
  rw [marked_tower_source_M_expand_ENTIRE_lookup _ unique ?_]
  · rw [marked_tower_native_M_key_ENTIRE_raw]
    have divided := (marked_tower_level_cold_M_ENTIRE_group_divmod listing colors indexing key.1 key.2).1
    rw [marked_tower_native_M_key_ENTIRE_raw] at divided
    exact divided
  · intro row inside
    obtain ⟨named,same⟩ := marked_tower_level_cold_M_accumulator_ENTIRE_image listing colors indexing row inside
    rw [←same,markedTowerSourceMSortedKey]
    exact (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr (List.mergeSort_perm _ _)

include colors indexing in
theorem marked_tower_level_cold_M_ENTIRE_key_image :
    ∀ row ∈ markedTowerSourceMCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children),
      ∃ key : LevelChildDegreeWord (listing.elements.length-1) (selectionSize listing.elements children) ×
        Fin (listing.elements.length-1+1),markedTowerNativeMKey key=row.1 :=
  marked_tower_source_M_expand_ENTIRE_key_image _
    (marked_tower_level_cold_M_accumulator_ENTIRE_image listing colors indexing)

include colors indexing in
theorem marked_tower_level_cold_M_ENTIRE_native_observation
    (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) observe=
    ((levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)).elements.map
      (fun key => (levelTowerReturnNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements children)
        (selectionSize listing.elements marks) key.1 key.2.val : Int)*observe (markedTowerNativeMKey key))).sum := by
  let keys := levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)
  have unique : (keys.elements.map markedTowerNativeMKey).Nodup := by
    apply nodup_map_on keys.nodup
    intro first _ second _ same
    exact marked_tower_native_M_key_ENTIRE_injective first second same
  have support : ∀ row ∈ markedTowerSourceMCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children),
      row.1∈keys.elements.map markedTowerNativeMKey := by
    intro row inside
    obtain ⟨key,same⟩ := marked_tower_level_cold_M_ENTIRE_key_image listing colors indexing row inside
    exact List.mem_map.mpr ⟨key,keys.complete key,same⟩
  rw [weighted_table_supported_observation _ _ unique support]
  simp only [List.map_map,Function.comp_def]
  exact congrArg List.sum (List.map_congr_left (fun key _ =>
    congrArg (fun w : Int => w*observe (markedTowerNativeMKey key))
      (marked_tower_level_cold_M_ENTIRE_native_getter listing colors indexing key)))

include colors indexing in
theorem marked_tower_level_cold_M_ENTIRE_original_observation
    (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) observe=
    ((levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r)).elements.map (fun graph =>
      observe (markedTowerNativeMKey (levelActualNamedReturnCoordinateInputKey listing indexing true graph)))).sum := by
  rw [marked_tower_level_cold_M_ENTIRE_native_observation listing colors indexing]
  symm
  have grouped := weighted_tag_grouping_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r)).elements
    (levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children))
    (levelActualNamedReturnCoordinateInputKey listing indexing true) (fun _ => (1 : Int))
    (fun key => observe (markedTowerNativeMKey key))
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  apply congrArg (fun n : Int => n*observe (markedTowerNativeMKey key))
  have fiber := weighted_subtype_sum_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
    (fun graph => levelActualNamedReturnCoordinateInputKey listing indexing true graph=key) (fun _ => (1 : Int))
  have constant := finite_listing_ones_integer
    (subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
      (fun graph => levelActualNamedReturnCoordinateInputKey listing indexing true graph=key))
  have cardinal := level_named_return_coordinate_fiber_native_count listing colors indexing true key
  apply Eq.trans _ (fiber.symm.trans (constant.trans (congrArg (fun n : Nat => (n : Int)) cardinal)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases same : levelActualNamedReturnCoordinateInputKey listing indexing true graph=key
  · simp only [ite_eq_left same]
  · simp only [ite_eq_right same]

include colors indexing in
/-- Every raw getter, with no degree/q/length range restriction, is its
    complete original physical graph fiber. -/
theorem marked_tower_level_cold_M_ENTIRE_original_getter (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerSourceMCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) wanted=
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
      (fun graph => markedTowerNativeMKey (levelActualNamedReturnCoordinateInputKey listing indexing true graph)=wanted)⟩ : Int) := by
  have observed := marked_tower_level_cold_M_ENTIRE_original_observation listing colors indexing
    (fun key => if key=wanted then 1 else 0)
  have fiber := weighted_subtype_sum_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
    (fun graph => markedTowerNativeMKey (levelActualNamedReturnCoordinateInputKey listing indexing true graph)=wanted)
    (fun _ => (1 : Int))
  exact observed.trans (fiber.symm.trans (finite_listing_ones_integer _))

include colors indexing in
theorem marked_tower_level_cold_M_ENTIRE_native_table_observation (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) observe=
    weightedTableObservation (markedTowerNativeMTable (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) observe := by
  have source := marked_tower_level_cold_M_ENTIRE_native_observation listing colors indexing observe
  have transport := marked_tower_native_ENTIRE_FULL_to_M_weighted_observation
    (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (fun key => observe (markedTowerNativeMKey key))
  have sparse := marked_tower_native_ENTIRE_FULL_to_sparse_M_table_observation
    (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) observe
  exact source.trans (transport.symm.trans sparse)

end PhysicalM
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

/-- The production FULL conversion preserves named order; it never sorts. -/
def markedTowerSourceMFullKey (key : MarkedTowerNativeMKey) : MarkedTowerNativeMKey :=
  (key.1+(key.2.map (fun tag => bitValue tag.2)).sum,
    key.2.map (fun tag => (tag.1+bitValue tag.2,tag.2)))

noncomputable def markedTowerSourceMFullCold (size mu chi : Nat) : FiniteWeightedTable MarkedTowerNativeMKey :=
  weightedTableCoalesce (weightedTablePushforward markedTowerSourceMFullKey (markedTowerSourceMCold size mu chi))

section PhysicalM
variable {V : Type u} {h r : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors indexing in
/-- Every actual divmod assertion succeeds, including repeated tags and J=0. -/
theorem marked_tower_level_cold_M_ENTIRE_all_row_divmod
    (row : MarkedTowerNativeMKey × Int)
    (inside : row∈markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) true
        ⟨[],[],markedTowerAssemblyColdCache⟩).1) :
    ∃ key : LevelChildDegreeWord (listing.elements.length-1) (selectionSize listing.elements children) ×
      Fin (listing.elements.length-1+1),
      markedTowerSourceMSortedKey (markedTowerNativeMKey key)=row.1 ∧
      row.2/(markedTowerSourceWordPermutations row.1.2).length=
        (levelTowerReturnNativeCoefficient (listing.elements.length-1) (selectionSize listing.elements children)
          (selectionSize listing.elements marks) key.1 key.2.val : Int) ∧
      row.2%(markedTowerSourceWordPermutations row.1.2).length=0 := by
  obtain ⟨key,same⟩ := marked_tower_level_cold_M_accumulator_ENTIRE_image listing colors indexing row inside
  refine ⟨key,same,?_⟩
  have unique := marked_tower_source_table_coalesce_ENTIRE_unique
    (weightedTablePushforward markedTowerSourceMAccumulatorKey
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) true
        ⟨[],[],markedTowerAssemblyColdCache⟩).1)
  have value := marked_tower_source_table_ENTIRE_entry_lookup _ unique row inside
  have divided := marked_tower_level_cold_M_ENTIRE_group_divmod listing colors indexing key.1 key.2
  rw [same] at divided
  dsimp only at divided
  unfold markedTowerSourceMAccumulator at divided
  rw [value] at divided
  have coordinates := congrArg Prod.snd same
  rw [marked_tower_native_M_key_ENTIRE_raw] at coordinates
  have count : (markedTowerSourceWordPermutations row.1.2).length=
      (markedTowerSourceWordPermutations (markedTowerChildWordRaw key.1)).length := by
    rw [←coordinates]
    exact marked_tower_source_word_permutations_ENTIRE_permutation_length (List.mergeSort_perm _ _)
  rw [count]
  exact divided

theorem marked_tower_original_M_full_ENTIRE_coordinates
    (graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) (some r)) :
    markedTowerSourceMFullKey (markedTowerNativeMKey (levelActualNamedReturnCoordinateInputKey listing indexing true graph))=
      markedTowerNativeMKey (levelActualNamedChildInputKey listing indexing graph) := by
  let key := levelActualNamedReturnCoordinateInputKey listing indexing true graph
  have gets := level_actual_named_return_coordinate_child_getters listing indexing true graph
  rw [marked_tower_native_M_key_ENTIRE_raw,marked_tower_native_M_key_ENTIRE_raw]
  apply Prod.ext
  · change key.2.val+((markedTowerChildWordRaw key.1).map (fun tag => bitValue tag.2)).sum=
      levelActualReturnInDegree listing graph.val (some r)
    have shots : ((markedTowerChildWordRaw key.1).map (fun tag => bitValue tag.2)).sum=
        levelIndexedChildReturnShots listing indexing graph.val (some r) := by
      simp only [markedTowerChildWordRaw,markedTowerChildWordRawTag,Function.comp_def,
        List.map_ofFn,levelIndexedChildReturnShots,finListing,List.finRange]
      exact congrArg List.sum (congrArg List.ofFn (funext (fun i => congrArg bitValue (congrArg Prod.snd (gets i)))))
    rw [shots,level_actual_named_return_coordinate_return_getter]
    exact (level_actual_full_hard_return_partition listing indexing graph.val (some r)).symm
  · change (markedTowerChildWordRaw key.1).map (fun tag => (tag.1+bitValue tag.2,tag.2))=
      markedTowerChildWordRaw (levelActualNamedChildInputKey listing indexing graph).1
    simp only [markedTowerChildWordRaw,markedTowerChildWordRawTag,Function.comp_def,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    have transformed := congrArg (fun tag : Nat×Bool => (tag.1+bitValue tag.2,tag.2)) (gets i)
    refine transformed.trans ?_
    exact Prod.ext (level_actual_out_degree_split listing graph.val (some r) (indexing.forward i).val).symm rfl

include colors indexing in
theorem marked_tower_level_cold_M_full_ENTIRE_original_observation (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMFullCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) observe=
    ((levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r)).elements.map (fun graph =>
      observe (markedTowerNativeMKey (levelActualNamedChildInputKey listing indexing graph)))).sum := by
  rw [markedTowerSourceMFullCold,weighted_table_coalesce_observation,weighted_table_pushforward_observation,
    marked_tower_level_cold_M_ENTIRE_original_observation listing colors indexing]
  exact congrArg List.sum (List.map_congr_left (fun graph _ =>
    congrArg observe (marked_tower_original_M_full_ENTIRE_coordinates listing indexing graph)))

include colors indexing in
theorem marked_tower_level_cold_M_full_ENTIRE_original_getter (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerSourceMFullCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) wanted=
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
      (fun graph => markedTowerNativeMKey (levelActualNamedChildInputKey listing indexing graph)=wanted)⟩ : Int) := by
  have observed := marked_tower_level_cold_M_full_ENTIRE_original_observation listing colors indexing
    (fun key => if key=wanted then 1 else 0)
  have fiber := weighted_subtype_sum_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
    (fun graph => markedTowerNativeMKey (levelActualNamedChildInputKey listing indexing graph)=wanted)
    (fun _ => (1 : Int))
  exact observed.trans (fiber.symm.trans (finite_listing_ones_integer _))

end PhysicalM
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_source_M_cold_ENTIRE_invalid (size mu chi : Nat)
    (invalid : ¬mu+chi+bitValue true≤size) : markedTowerSourceMCold size mu chi=[] := by
  unfold markedTowerSourceMCold
  rw [marked_tower_level_raw_cached_source_ENTIRE_invalid_miss
    (markedTowerAssemblyCachedSource []) size mu chi true _ rfl invalid]
  rfl

/-- All numeric budgets, including every rejected budget, and every signed
    observation of the literal ordered M table. -/
theorem marked_tower_source_M_cold_ENTIRE_native_observation (size mu chi : Nat)
    (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMCold size mu chi) observe=
    ((levelReturnNativeNamedKeyListing size chi).elements.map (fun key =>
      (levelTowerReturnNativeCoefficient size chi mu key.1 key.2.val : Int)*observe (markedTowerNativeMKey key))).sum := by
  by_cases guard : mu+chi+bitValue true≤size
  · let listing := levelNumericInputListing size mu chi true
    let indexing := (finLabelIso (level_numeric_input_child_count size mu chi true)).trans
      (levelCanonicalChildVertexLabels size mu chi true)
    have result := marked_tower_level_cold_M_ENTIRE_native_observation listing
      (levelNumericInputColorSpec size mu chi true) indexing observe
    rw [level_numeric_input_parent_size size mu chi true guard,level_numeric_input_mark_count,
      level_numeric_input_child_count] at result
    exact result
  · rw [marked_tower_source_M_cold_ENTIRE_invalid size mu chi guard]
    have zero : ∀ key : LevelChildDegreeWord size chi × Fin (size+1),
        levelTowerReturnNativeCoefficient size chi mu key.1 key.2.val=0 :=
      fun key => level_native_named_return_coordinate_invalid _ _ _ _ _ _ _ guard
    simp only [zero,Int.natCast_zero,Int.zero_mul,sum_map_zero_integer]
    rfl

theorem marked_tower_source_M_cold_ENTIRE_native_table_observation (size mu chi : Nat)
    (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMCold size mu chi) observe=
      weightedTableObservation (markedTowerNativeMTable size mu chi) observe := by
  have source := marked_tower_source_M_cold_ENTIRE_native_observation size mu chi observe
  have transport := marked_tower_native_ENTIRE_FULL_to_M_weighted_observation size mu chi
    (fun key => observe (markedTowerNativeMKey key))
  have sparse := marked_tower_native_ENTIRE_FULL_to_sparse_M_table_observation size mu chi observe
  exact source.trans (transport.symm.trans sparse)

theorem marked_tower_source_M_cold_ENTIRE_native_getter (size mu chi : Nat)
    (key : LevelChildDegreeWord size chi × Fin (size+1)) :
    weightedTableLookup (markedTowerSourceMCold size mu chi) (markedTowerNativeMKey key)=
      (levelTowerReturnNativeCoefficient size chi mu key.1 key.2.val : Int) := by
  have source := marked_tower_source_M_cold_ENTIRE_native_observation size mu chi
    (fun wanted => if wanted=markedTowerNativeMKey key then 1 else 0)
  refine source.trans ?_
  have point : ∀ candidate : LevelChildDegreeWord size chi × Fin (size+1),
      (levelTowerReturnNativeCoefficient size chi mu candidate.1 candidate.2.val : Int)*
        (if markedTowerNativeMKey candidate=markedTowerNativeMKey key then 1 else 0)=
      if candidate=key then (levelTowerReturnNativeCoefficient size chi mu key.1 key.2.val : Int) else 0 := by
    intro candidate
    by_cases same : candidate=key
    · subst candidate; simp
    · have different : markedTowerNativeMKey candidate≠markedTowerNativeMKey key :=
        fun h => same (marked_tower_native_M_key_ENTIRE_injective candidate key h)
      simp only [ite_eq_right different,Int.mul_zero,ite_eq_right same]
  rw [congrArg List.sum (List.map_congr_left (fun candidate _ => point candidate))]
  exact sum_map_single_integer (levelReturnNativeNamedKeyListing size chi).nodup key
    ((levelReturnNativeNamedKeyListing size chi).complete key) _

/-- ALL unbounded raw-key lookups agree with the protected native sparse M
    dictionary; out-of-range words/q are included. -/
theorem marked_tower_source_M_cold_ENTIRE_raw_getter (size mu chi : Nat) (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerSourceMCold size mu chi) wanted=
      weightedTableLookup (markedTowerNativeMTable size mu chi) wanted :=
  marked_tower_source_M_cold_ENTIRE_native_table_observation size mu chi _

/-- This is the actual source assertion over every row the cold accumulator
    visits; rejected budgets visit no rows. -/
theorem marked_tower_source_M_cold_ENTIRE_all_assertions (size mu chi : Nat) :
    ∀ row ∈ markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi true
        ⟨[],[],markedTowerAssemblyColdCache⟩).1,
      row.2%(markedTowerSourceWordPermutations row.1.2).length=0 := by
  by_cases guard : mu+chi+bitValue true≤size
  · let listing := levelNumericInputListing size mu chi true
    let indexing := (finLabelIso (level_numeric_input_child_count size mu chi true)).trans
      (levelCanonicalChildVertexLabels size mu chi true)
    have result := marked_tower_level_cold_M_ENTIRE_all_row_divmod listing
      (levelNumericInputColorSpec size mu chi true) indexing
    rw [level_numeric_input_parent_size size mu chi true guard,level_numeric_input_mark_count,
      level_numeric_input_child_count] at result
    intro row inside
    obtain ⟨_,_,_,remainder⟩ := result row inside
    exact remainder
  · rw [marked_tower_level_raw_cached_source_ENTIRE_invalid_miss
      (markedTowerAssemblyCachedSource []) size mu chi true _ rfl guard]
    intro row inside
    cases inside

section PhysicalFull
variable {V : Type u} {h r : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors indexing in
theorem marked_tower_level_cold_M_full_ENTIRE_native_observation (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMFullCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) observe=
    ((levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children)).elements.map
      (fun key => (levelRefinedNativeNamedChildCoefficient (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) true key.1 key.2.val : Int)*
        observe (markedTowerNativeMKey key))).sum := by
  rw [marked_tower_level_cold_M_full_ENTIRE_original_observation listing colors indexing]
  have grouped := weighted_tag_grouping_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r)).elements
    (levelReturnNativeNamedKeyListing (listing.elements.length-1) (selectionSize listing.elements children))
    (levelActualNamedChildInputKey listing indexing) (fun _ => (1 : Int))
    (fun key => observe (markedTowerNativeMKey key))
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  apply congrArg (fun n : Int => n*observe (markedTowerNativeMKey key))
  have predicates : (fun graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) (some r) =>
        levelActualNamedChildInputKey listing indexing graph=key)=
      LevelNamedChildInputSelection listing indexing (some r) key.1 key.2.val := by
    funext graph
    exact propext (level_actual_named_child_input_key_selection listing indexing graph key)
  have cardinal := level_named_input_native_coefficient_count listing colors indexing key.1 key.2.val
  rw [←predicates] at cardinal
  have fiber := weighted_subtype_sum_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
    (fun graph => levelActualNamedChildInputKey listing indexing graph=key) (fun _ => (1 : Int))
  have constant := finite_listing_ones_integer
    (subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
      (fun graph => levelActualNamedChildInputKey listing indexing graph=key))
  apply Eq.trans _ (fiber.symm.trans (constant.trans (congrArg (fun n : Nat => (n : Int)) cardinal)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases same : levelActualNamedChildInputKey listing indexing graph=key
  · simp only [ite_eq_left same]
  · simp only [ite_eq_right same]

end PhysicalFull

/-- The literal FULL wrapper equals the FULL native table at ALL numeric
    budgets, without an assumed supported child word or sorted named roster. -/
theorem marked_tower_source_M_full_cold_ENTIRE_native_observation (size mu chi : Nat)
    (observe : MarkedTowerNativeMKey → Int) :
    weightedTableObservation (markedTowerSourceMFullCold size mu chi) observe=
    ((levelReturnNativeNamedKeyListing size chi).elements.map (fun key =>
      (levelRefinedNativeNamedChildCoefficient size mu chi true key.1 key.2.val : Int)*
        observe (markedTowerNativeMKey key))).sum := by
  by_cases guard : mu+chi+bitValue true≤size
  · let listing := levelNumericInputListing size mu chi true
    let indexing := (finLabelIso (level_numeric_input_child_count size mu chi true)).trans
      (levelCanonicalChildVertexLabels size mu chi true)
    have result := marked_tower_level_cold_M_full_ENTIRE_native_observation listing
      (levelNumericInputColorSpec size mu chi true) indexing observe
    rw [level_numeric_input_parent_size size mu chi true guard,level_numeric_input_mark_count,
      level_numeric_input_child_count] at result
    exact result
  · unfold markedTowerSourceMFullCold
    rw [marked_tower_source_M_cold_ENTIRE_invalid size mu chi guard]
    have zero : ∀ key : LevelChildDegreeWord size chi × Fin (size+1),
        levelRefinedNativeNamedChildCoefficient size mu chi true key.1 key.2.val=0 :=
      fun key => level_refined_native_named_child_invalid _ _ _ _ _ _ guard
    simp only [zero,Int.natCast_zero,Int.zero_mul,sum_map_zero_integer]
    rfl

theorem marked_tower_source_M_full_cold_ENTIRE_native_getter (size mu chi : Nat)
    (key : LevelChildDegreeWord size chi × Fin (size+1)) :
    weightedTableLookup (markedTowerSourceMFullCold size mu chi) (markedTowerNativeMKey key)=
      (levelRefinedNativeNamedChildCoefficient size mu chi true key.1 key.2.val : Int) := by
  have source := marked_tower_source_M_full_cold_ENTIRE_native_observation size mu chi
    (fun wanted => if wanted=markedTowerNativeMKey key then 1 else 0)
  refine source.trans ?_
  have point : ∀ candidate : LevelChildDegreeWord size chi × Fin (size+1),
      (levelRefinedNativeNamedChildCoefficient size mu chi true candidate.1 candidate.2.val : Int)*
        (if markedTowerNativeMKey candidate=markedTowerNativeMKey key then 1 else 0)=
      if candidate=key then (levelRefinedNativeNamedChildCoefficient size mu chi true key.1 key.2.val : Int) else 0 := by
    intro candidate
    by_cases same : candidate=key
    · subst candidate; simp
    · have different : markedTowerNativeMKey candidate≠markedTowerNativeMKey key :=
        fun h => same (marked_tower_native_M_key_ENTIRE_injective candidate key h)
      simp only [ite_eq_right different,Int.mul_zero,ite_eq_right same]
  rw [congrArg List.sum (List.map_congr_left (fun candidate _ => point candidate))]
  exact sum_map_single_integer (levelReturnNativeNamedKeyListing size chi).nodup key
    ((levelReturnNativeNamedKeyListing size chi).complete key) _

theorem marked_tower_source_M_full_cold_ENTIRE_raw_getter (size mu chi : Nat)
    (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerSourceMFullCold size mu chi) wanted=
    ((levelReturnNativeNamedKeyListing size chi).elements.map (fun key =>
      (levelRefinedNativeNamedChildCoefficient size mu chi true key.1 key.2.val : Int)*
        (if markedTowerNativeMKey key=wanted then 1 else 0))).sum :=
  marked_tower_source_M_full_cold_ENTIRE_native_observation size mu chi _

theorem marked_tower_source_M_cold_ENTIRE_unique (size mu chi : Nat) :
    ((markedTowerSourceMCold size mu chi).map Prod.fst).Nodup :=
  marked_tower_source_table_coalesce_ENTIRE_unique _

theorem marked_tower_source_M_full_cold_ENTIRE_unique (size mu chi : Nat) :
    ((markedTowerSourceMFullCold size mu chi).map Prod.fst).Nodup :=
  marked_tower_source_table_coalesce_ENTIRE_unique _

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u v

/-- Additive dictionary insertion preserves strictly positive stored rows. -/
theorem marked_tower_source_table_insert_ENTIRE_positive {K : Type u} [DecidableEq K]
    (added : K×Int) (table : FiniteWeightedTable K) (newPositive : 0<added.2)
    (positive : ∀ row∈table,0<row.2) : ∀ row∈weightedTableInsert added table,0<row.2 := by
  induction table with
  | nil =>
    intro row inside
    exact (List.mem_singleton.mp inside) ▸ newPositive
  | cons head tail ih =>
    have first := positive head List.mem_cons_self
    have rest : ∀ row∈tail,0<row.2 := fun row inside => positive row (List.mem_cons_of_mem head inside)
    by_cases same : head.1=added.1
    · rw [weightedTableInsert,ite_eq_left same]
      intro row inside
      rcases List.mem_cons.mp inside with equal | member
      · subst row
        exact Int.add_pos first newPositive
      · exact rest row member
    · rw [weightedTableInsert,ite_eq_right same]
      intro row inside
      rcases List.mem_cons.mp inside with equal | member
      · exact equal ▸ first
      · exact ih rest row member

theorem marked_tower_source_table_coalesce_ENTIRE_positive {K : Type u} [DecidableEq K]
    (table : FiniteWeightedTable K) (positive : ∀ row∈table,0<row.2) :
    ∀ row∈weightedTableCoalesce table,0<row.2 := by
  induction table with
  | nil => intro row inside; cases inside
  | cons head tail ih =>
    exact marked_tower_source_table_insert_ENTIRE_positive head _ (positive head List.mem_cons_self)
      (ih (fun row inside => positive row (List.mem_cons_of_mem head inside)))

theorem marked_tower_source_M_cold_accumulator_ENTIRE_positive (size mu chi : Nat) :
    ∀ row∈markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi true
        ⟨[],[],markedTowerAssemblyColdCache⟩).1,0<row.2 := by
  apply marked_tower_source_table_coalesce_ENTIRE_positive
  intro row inside
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp inside
  exact (marked_tower_level_assembly_cached_ENTIRE_cold_dictionary size mu chi true).1.1 original member

section PhysicalM
variable {V : Type v} {h r : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors indexing in
theorem marked_tower_level_cold_M_ENTIRE_positive :
    ∀ row∈markedTowerSourceMCold (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children),0<row.2 := by
  apply marked_tower_source_table_coalesce_ENTIRE_positive
  intro row inside
  obtain ⟨source,member,emitted⟩ := List.mem_flatMap.mp inside
  obtain ⟨word,_,rfl⟩ := List.mem_map.mp emitted
  obtain ⟨key,same,divided,_⟩ := marked_tower_level_cold_M_ENTIRE_all_row_divmod listing colors indexing source member
  change 0<source.2/(markedTowerSourceWordPermutations source.1.2).length
  rw [divided]
  have mult := marked_tower_level_cold_M_ENTIRE_group_multiplicity listing colors indexing key.1 key.2
  rw [same] at mult
  have unique := marked_tower_source_table_coalesce_ENTIRE_unique
    (weightedTablePushforward markedTowerSourceMAccumulatorKey
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) true
        ⟨[],[],markedTowerAssemblyColdCache⟩).1)
  have value := marked_tower_source_table_ENTIRE_entry_lookup _ unique source member
  unfold markedTowerSourceMAccumulator at mult
  rw [value] at mult
  have positive := marked_tower_source_M_cold_accumulator_ENTIRE_positive (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children) source member
  have nonzero : levelTowerReturnNativeCoefficient (listing.elements.length-1)
      (selectionSize listing.elements children) (selectionSize listing.elements marks) key.1 key.2.val≠0 := by
    intro zero
    rw [zero,Int.natCast_zero,Int.mul_zero] at mult
    omega
  exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero nonzero)
end PhysicalM

theorem marked_tower_source_M_cold_ENTIRE_positive (size mu chi : Nat) :
    ∀ row∈markedTowerSourceMCold size mu chi,0<row.2 := by
  by_cases guard : mu+chi+bitValue true≤size
  · let listing := levelNumericInputListing size mu chi true
    let indexing := (finLabelIso (level_numeric_input_child_count size mu chi true)).trans
      (levelCanonicalChildVertexLabels size mu chi true)
    have result := marked_tower_level_cold_M_ENTIRE_positive listing
      (levelNumericInputColorSpec size mu chi true) indexing
    rw [level_numeric_input_parent_size size mu chi true guard,level_numeric_input_mark_count,
      level_numeric_input_child_count] at result
    exact result
  · rw [marked_tower_source_M_cold_ENTIRE_invalid size mu chi guard]
    intro row inside
    cases inside

theorem marked_tower_source_M_full_cold_ENTIRE_positive (size mu chi : Nat) :
    ∀ row∈markedTowerSourceMFullCold size mu chi,0<row.2 := by
  apply marked_tower_source_table_coalesce_ENTIRE_positive
  intro row inside
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp inside
  exact marked_tower_source_M_cold_ENTIRE_positive size mu chi original member

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
universe u

/-- A positive dictionary with unique keys stores exactly its positive getters. -/
theorem marked_tower_source_table_ENTIRE_row_iff {K : Type u} [DecidableEq K]
    (table : FiniteWeightedTable K) (unique : (table.map Prod.fst).Nodup)
    (positive : ∀ row∈table,0<row.2) (wanted : K) (value : Int) :
    (wanted,value)∈table ↔ value=weightedTableLookup table wanted ∧ 0<value := by
  constructor
  · intro member
    exact ⟨(marked_tower_source_table_ENTIRE_entry_lookup table unique _ member).symm,
      positive _ member⟩
  · rintro ⟨getter,greater⟩
    by_cases present : wanted∈table.map Prod.fst
    · obtain ⟨row,inside,same⟩ := List.mem_map.mp present
      have exactValue := marked_tower_source_table_ENTIRE_entry_lookup table unique row inside
      rw [same] at exactValue
      have weight : row.2=value := exactValue.symm.trans getter.symm
      have pair : row=(wanted,value) := Prod.ext same weight
      exact pair ▸ inside
    · have zero := marked_tower_source_table_ENTIRE_absent_lookup table wanted present
      rw [zero] at getter
      omega

/-- Exact literal M rows at every numeric budget and every unbounded key. -/
theorem marked_tower_source_M_cold_ENTIRE_row_iff (size mu chi : Nat)
    (wanted : MarkedTowerNativeMKey) (value : Int) :
    (wanted,value)∈markedTowerSourceMCold size mu chi ↔
      value=weightedTableLookup (markedTowerNativeMTable size mu chi) wanted ∧ 0<value := by
  rw [marked_tower_source_table_ENTIRE_row_iff _
    (marked_tower_source_M_cold_ENTIRE_unique size mu chi)
    (marked_tower_source_M_cold_ENTIRE_positive size mu chi),
    marked_tower_source_M_cold_ENTIRE_raw_getter]

/-- Exact literal FULL rows, preserving the complete named child order. -/
theorem marked_tower_source_M_full_cold_ENTIRE_row_iff (size mu chi : Nat)
    (wanted : MarkedTowerNativeMKey) (value : Int) :
    (wanted,value)∈markedTowerSourceMFullCold size mu chi ↔
      value=((levelReturnNativeNamedKeyListing size chi).elements.map (fun key =>
        (levelRefinedNativeNamedChildCoefficient size mu chi true key.1 key.2.val : Int)*
          (if markedTowerNativeMKey key=wanted then 1 else 0))).sum ∧ 0<value := by
  rw [marked_tower_source_table_ENTIRE_row_iff _
    (marked_tower_source_M_full_cold_ENTIRE_unique size mu chi)
    (marked_tower_source_M_full_cold_ENTIRE_positive size mu chi),
    marked_tower_source_M_full_cold_ENTIRE_raw_getter]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

def markedTowerRootDegreeWordRaw {bound chi : Nat} (word : Fin chi → Fin (bound+1)) : List Nat :=
  (List.ofFn word).map Fin.val

def markedTowerSourceRSortedKey (word : List Nat) : List Nat :=
  word.mergeSort (fun a b => decide (a≤b))

def markedTowerSourceRAccumulatorKey (key : MarkedTowerLevelLiteralParentKey) : List Nat :=
  markedTowerSourceRSortedKey (key.2.2.1.map Prod.fst)

noncomputable def markedTowerSourceRAccumulator (table : FiniteWeightedTable MarkedTowerLevelLiteralParentKey) :
    FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce (weightedTablePushforward markedTowerSourceRAccumulatorKey table)

theorem marked_tower_source_R_sort_ENTIRE_permutation (first second : List Nat) :
    markedTowerSourceRSortedKey first=markedTowerSourceRSortedKey second ↔ first.Perm second := by
  unfold markedTowerSourceRSortedKey
  constructor
  · intro same
    exact (List.mergeSort_perm first _).symm.trans (same ▸ List.mergeSort_perm second _)
  · intro perm
    apply List.Perm.eq_of_pairwise (le := fun a b : Nat => a≤b)
    · intro a b _ _ ab ba
      exact Nat.le_antisymm ab ba
    · have trans : ∀ a b c : Nat,decide (a≤b)=true → decide (b≤c)=true → decide (a≤c)=true := by
        intro a b c ab bc
        simp only [decide_eq_true_eq] at *
        omega
      have total : ∀ a b : Nat,(decide (a≤b) || decide (b≤a))=true := by
        intro a b
        simp only [Bool.or_eq_true,decide_eq_true_eq]
        omega
      simpa only [decide_eq_true_eq] using List.pairwise_mergeSort trans total first
    · have trans : ∀ a b c : Nat,decide (a≤b)=true → decide (b≤c)=true → decide (a≤c)=true := by
        intro a b c ab bc
        simp only [decide_eq_true_eq] at *
        omega
      have total : ∀ a b : Nat,(decide (a≤b) || decide (b≤a))=true := by
        intro a b
        simp only [Bool.or_eq_true,decide_eq_true_eq]
        omega
      simpa only [decide_eq_true_eq] using List.pairwise_mergeSort trans total second
    · exact (List.mergeSort_perm first _).trans (perm.trans (List.mergeSort_perm second _).symm)

theorem marked_tower_root_degree_word_ENTIRE_injective {bound chi : Nat}
    (first second : Fin chi → Fin (bound+1))
    (same : markedTowerRootDegreeWordRaw first=markedTowerRootDegreeWordRaw second) : first=second := by
  funext i
  apply Fin.ext
  have coord := congrArg (fun xs => xs[i.val]?) same
  simpa [markedTowerRootDegreeWordRaw,List.getElem?_ofFn,i.isLt] using coord

theorem marked_tower_root_degree_word_ENTIRE_permutation_image {bound chi : Nat}
    (word : Fin chi → Fin (bound+1)) (raw : List Nat)
    (perm : raw.Perm (markedTowerRootDegreeWordRaw word)) :
    ∃ candidate : Fin chi → Fin (bound+1),markedTowerRootDegreeWordRaw candidate=raw := by
  have size : raw.length=chi := by
    simpa only [markedTowerRootDegreeWordRaw,List.length_map,List.length_ofFn] using perm.length_eq
  have bounded : ∀ n∈raw,n<bound+1 := by
    intro n inside
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp inside)
    exact a.isLt
  let candidate : Fin chi → Fin (bound+1) := fun i =>
    ⟨raw[i.val]'(by rw [size]; exact i.isLt),bounded _ (List.getElem_mem _)⟩
  refine ⟨candidate,?_⟩
  apply List.ext_getElem
  · simp only [markedTowerRootDegreeWordRaw,List.length_map,List.length_ofFn]
    exact size.symm
  · intro i hi hj
    simp only [markedTowerRootDegreeWordRaw,List.getElem_map,List.getElem_ofFn,candidate]

noncomputable def markedTowerRootDegreePermutationLabels {bound chi : Nat}
    (word : Fin chi → Fin (bound+1)) :
    LabelIso {candidate : Fin chi → Fin (bound+1) //
      (markedTowerRootDegreeWordRaw candidate).Perm (markedTowerRootDegreeWordRaw word)}
      {raw : List Nat // raw.Perm (markedTowerRootDegreeWordRaw word)} where
  forward := fun candidate => ⟨markedTowerRootDegreeWordRaw candidate.val,candidate.property⟩
  backward := fun raw =>
    let candidate := Classical.choose (marked_tower_root_degree_word_ENTIRE_permutation_image word raw.val raw.property)
    let same := Classical.choose_spec (marked_tower_root_degree_word_ENTIRE_permutation_image word raw.val raw.property)
    ⟨candidate,same ▸ raw.property⟩
  left_inverse := by
    intro candidate
    apply Subtype.ext
    exact marked_tower_root_degree_word_ENTIRE_injective _ _
      (Classical.choose_spec (marked_tower_root_degree_word_ENTIRE_permutation_image word
        (markedTowerRootDegreeWordRaw candidate.val) candidate.property))
  right_inverse := by
    intro raw
    apply Subtype.ext
    exact Classical.choose_spec (marked_tower_root_degree_word_ENTIRE_permutation_image word raw.val raw.property)

theorem marked_tower_root_degree_word_ENTIRE_permutation_count (vertices chi : Nat)
    (word : Fin chi → Fin (vertices-1+1)) :
    (subtypeListing (levelRootNativeDegreeWordListing vertices chi) (fun candidate =>
      (markedTowerRootDegreeWordRaw candidate).Perm (markedTowerRootDegreeWordRaw word))).elements.length=
      (markedTowerSourceWordPermutations (markedTowerRootDegreeWordRaw word)).length := by
  let labels := markedTowerRootDegreePermutationLabels word
  have count := bijection_listing_length
    (subtypeListing (levelRootNativeDegreeWordListing vertices chi) (fun candidate =>
      (markedTowerRootDegreeWordRaw candidate).Perm (markedTowerRootDegreeWordRaw word)))
    (markedTowerSourcePermutationListing (markedTowerRootDegreeWordRaw word))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  simpa only [markedTowerSourcePermutationListing,List.length_map,List.length_attach] using count

theorem marked_tower_native_R_ENTIRE_permutation_invariant (vertices mu chi : Nat)
    (first second : Fin chi → Fin (vertices-1+1))
    (perm : (markedTowerRootDegreeWordRaw first).Perm (markedTowerRootDegreeWordRaw second)) :
    levelRootNativeTableCoefficient vertices chi mu first=levelRootNativeTableCoefficient vertices chi mu second := by
  by_cases empty : vertices=0
  · subst vertices
    rw [level_root_native_table_empty,level_root_native_table_empty]
  · rw [levelRootNativeTableCoefficient,ite_eq_right empty,levelRootNativeTableCoefficient,ite_eq_right empty]
    apply marked_tower_native_named_ENTIRE_histogram_invariant
    apply (marked_tower_child_word_raw_ENTIRE_permutation _ _).mp
    have tagged := perm.map (fun t => (t,false))
    simpa only [markedTowerRootDegreeWordRaw,markedTowerChildWordRaw,markedTowerChildWordRawTag,
      List.map_map,Function.comp_def,List.map_ofFn] using tagged

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_native_R_ENTIRE_sorted_group (vertices mu chi : Nat)
    (word : Fin chi → Fin (vertices-1+1)) :
    ((levelRootNativeDegreeWordListing vertices chi).elements.map (fun candidate =>
      (levelRootNativeTableCoefficient vertices chi mu candidate : Int)*
        (if markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw candidate)=
          markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word) then 1 else 0))).sum=
      ((markedTowerSourceWordPermutations (markedTowerRootDegreeWordRaw word)).length : Int)*
        (levelRootNativeTableCoefficient vertices chi mu word : Int) := by
  have point : ∀ candidate : Fin chi → Fin (vertices-1+1),
      (levelRootNativeTableCoefficient vertices chi mu candidate : Int)*
        (if markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw candidate)=
          markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word) then 1 else 0)=
      if markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw candidate)=
          markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word) then
        (levelRootNativeTableCoefficient vertices chi mu word : Int) else 0 := by
    intro candidate
    by_cases same : markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw candidate)=
        markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word)
    · rw [ite_eq_left same,ite_eq_left same,Int.mul_one]
      exact congrArg (fun n : Nat => (n : Int)) (marked_tower_native_R_ENTIRE_permutation_invariant _ _ _ _ _
        ((marked_tower_source_R_sort_ENTIRE_permutation _ _).mp same))
    · rw [ite_eq_right same,ite_eq_right same,Int.mul_zero]
  rw [congrArg List.sum (List.map_congr_left (fun candidate _ => point candidate)),sum_map_indicator_filter_integer]
  apply congrArg (fun n : Nat => (n : Int)*(levelRootNativeTableCoefficient vertices chi mu word : Int))
  have count := marked_tower_root_degree_word_ENTIRE_permutation_count vertices chi word
  rw [subtypeListing_length] at count
  refine Eq.trans ?_ count
  apply congrArg List.length
  apply List.filter_congr
  intro candidate _
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,marked_tower_source_R_sort_ENTIRE_permutation])

noncomputable def markedTowerActualRootDegreeWord {V : Type u} {h : V} {seeds children : V → Prop}
    (listing : FiniteListing V)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})
    (graph : LevelMarkedFlatGraph V h seeds none) :
    Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1) :=
  fun i => ((levelActualNamedChildInputKey listing indexing graph).1 i).1

theorem marked_tower_actual_root_degree_word_ENTIRE_selection {V : Type u} {h : V} {seeds children : V → Prop}
    (listing : FiniteListing V)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})
    (graph : LevelMarkedFlatGraph V h seeds none)
    (word : Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1)) :
    markedTowerActualRootDegreeWord listing indexing graph=word ↔
      LevelRootNamedChildInputSelection listing indexing word graph := by
  constructor
  · intro same i
    exact congrArg Fin.val (congrFun same i)
  · intro selected
    funext i
    exact Fin.ext (selected i)

section Physical
variable {V : Type u} {h : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors in
theorem marked_tower_original_R_ENTIRE_raw_named_coordinate
    (graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) none) :
    markedTowerSourceRAccumulatorKey (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph)=
      markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw (markedTowerActualRootDegreeWord listing indexing graph)) := by
  have joined := marked_tower_original_M_ENTIRE_raw_named_coordinate listing colors indexing graph
  rw [marked_tower_native_M_key_ENTIRE_raw] at joined
  have words := congrArg Prod.snd joined
  change (markedTowerLevelActualReducedDictionaryKey (marks := marks) listing graph).2.2.1=
    (markedTowerChildWordRaw (levelActualNamedReturnCoordinateInputKey listing indexing true graph).1).mergeSort
      markedTowerLevelRawChildLE at words
  unfold markedTowerSourceRAccumulatorKey
  rw [words]
  apply (marked_tower_source_R_sort_ENTIRE_permutation _ _).mpr
  have perm := (List.mergeSort_perm
    (markedTowerChildWordRaw (levelActualNamedReturnCoordinateInputKey listing indexing true graph).1)
    markedTowerLevelRawChildLE).map Prod.fst
  have original :
      (markedTowerChildWordRaw (levelActualNamedReturnCoordinateInputKey listing indexing true graph).1).map Prod.fst=
      markedTowerRootDegreeWordRaw (markedTowerActualRootDegreeWord listing indexing graph) := by
    simp only [markedTowerChildWordRaw,markedTowerRootDegreeWordRaw,Function.comp_def,List.map_ofFn,
      markedTowerChildWordRawTag,markedTowerActualRootDegreeWord,levelActualNamedReturnCoordinateInputKey,
      levelChildWordWithoutReturn,levelActualNamedChildInputKey,levelActualReturnShot,reduceCtorEq,
      false_and,exists_false,decide_false,bitValue,Nat.sub_zero]
  exact original ▸ perm

include colors in
theorem marked_tower_level_cold_R_accumulator_ENTIRE_original_observation (observe : List Nat → Int) :
    weightedTableObservation (markedTowerSourceRAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) false
        ⟨[],[],markedTowerAssemblyColdCache⟩).1) observe=
      ((levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none).elements.map
        (fun graph => observe (markedTowerSourceRSortedKey
          (markedTowerRootDegreeWordRaw (markedTowerActualRootDegreeWord listing indexing graph))))).sum := by
  rw [markedTowerSourceRAccumulator,weighted_table_coalesce_observation,weighted_table_pushforward_observation]
  have run := marked_tower_level_assembly_cached_ENTIRE_cold_dictionary
    (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) false
  rw [weighted_table_lookup_observation_ext _ _ run.1.2.1]
  have original := marked_tower_level_reduced_dictionary_ENTIRE_original_graph_observation listing colors
    (fun key => observe (markedTowerSourceRAccumulatorKey key))
  refine original.trans ?_
  exact congrArg List.sum (List.map_congr_left (fun graph _ =>
    congrArg observe (marked_tower_original_R_ENTIRE_raw_named_coordinate listing colors indexing graph)))

include colors indexing in
theorem marked_tower_level_cold_R_accumulator_ENTIRE_native_observation (observe : List Nat → Int) :
    weightedTableObservation (markedTowerSourceRAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) false
        ⟨[],[],markedTowerAssemblyColdCache⟩).1) observe=
      ((levelRootNativeDegreeWordListing listing.elements.length (selectionSize listing.elements children)).elements.map
        (fun word => (levelRootNativeTableCoefficient listing.elements.length (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word : Int)*observe (markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word)))).sum := by
  rw [marked_tower_level_cold_R_accumulator_ENTIRE_original_observation listing colors indexing]
  have grouped := weighted_tag_grouping_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none).elements
    (levelRootNativeDegreeWordListing listing.elements.length (selectionSize listing.elements children))
    (markedTowerActualRootDegreeWord listing indexing) (fun _ => (1 : Int))
    (fun word => observe (markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word)))
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  apply congrArg (fun n : Int => n*observe (markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word)))
  have predicates : (fun graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) none =>
      markedTowerActualRootDegreeWord listing indexing graph=word)=
      LevelRootNamedChildInputSelection listing indexing word := by
    funext graph
    exact propext (marked_tower_actual_root_degree_word_ENTIRE_selection listing indexing graph word)
  have cardinal := level_root_named_input_native_count listing colors indexing word
  rw [←predicates] at cardinal
  have fiber := weighted_subtype_sum_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none)
    (fun graph => markedTowerActualRootDegreeWord listing indexing graph=word) (fun _ => (1 : Int))
  have constant := finite_listing_ones_integer
    (subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none)
      (fun graph => markedTowerActualRootDegreeWord listing indexing graph=word))
  apply Eq.trans _ (fiber.symm.trans (constant.trans (congrArg (fun n : Nat => (n : Int)) cardinal)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases same : markedTowerActualRootDegreeWord listing indexing graph=word
  · simp only [ite_eq_left same]
  · simp only [ite_eq_right same]
end Physical
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

/-- Literal _ff_ordered, including repeated degrees and the empty word. -/
noncomputable def markedTowerSourceRExpand (acc : FiniteWeightedTable (List Nat)) :
    FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce (acc.flatMap (fun row =>
    (markedTowerSourceWordPermutations row.1).map (fun word =>
      (word,row.2/(markedTowerSourceWordPermutations row.1).length))))

theorem marked_tower_source_R_expand_ENTIRE_lookup (acc : FiniteWeightedTable (List Nat))
    (unique : (acc.map Prod.fst).Nodup)
    (sorted : ∀ row∈acc,markedTowerSourceRSortedKey row.1=row.1) (wanted : List Nat) :
    weightedTableLookup (markedTowerSourceRExpand acc) wanted=
      weightedTableLookup acc (markedTowerSourceRSortedKey wanted)/
        (markedTowerSourceWordPermutations wanted).length := by
  rw [markedTowerSourceRExpand]
  change weightedTableObservation (weightedTableCoalesce _) _=_
  rw [weighted_table_coalesce_observation]
  change weightedTableLookup (acc.flatMap _) wanted=_
  rw [marked_tower_source_table_ENTIRE_flatMap_lookup]
  have rowLookup : ∀ row∈acc,
      weightedTableLookup ((markedTowerSourceWordPermutations row.1).map (fun word =>
        (word,row.2/(markedTowerSourceWordPermutations row.1).length))) wanted=
      (row.2/(markedTowerSourceWordPermutations wanted).length)*
        (if row.1=markedTowerSourceRSortedKey wanted then 1 else 0) := by
    intro row inside
    by_cases same : row.1=markedTowerSourceRSortedKey wanted
    · have perm : row.1.Perm wanted := same ▸ List.mergeSort_perm wanted _
      have counts := marked_tower_source_word_permutations_ENTIRE_permutation_length perm
      have member := (marked_tower_source_word_permutations_ENTIRE_member row.1 wanted).mpr perm.symm
      rw [ite_eq_left same,Int.mul_one]
      unfold weightedTableLookup weightedTableObservation
      simp only [List.map_map,Function.comp_def]
      rw [counts]
      have point : ∀ word : List Nat,
          row.2/(markedTowerSourceWordPermutations wanted).length*(if word=wanted then 1 else 0)=
          if word=wanted then row.2/(markedTowerSourceWordPermutations wanted).length else 0 := by
        intro word
        by_cases equal : word=wanted <;> simp [equal]
      rw [congrArg List.sum (List.map_congr_left (fun word _ => point word))]
      exact sum_map_single_integer (uniqueList_nodup _) wanted member _
    · rw [ite_eq_right same,Int.mul_zero]
      unfold weightedTableLookup weightedTableObservation
      simp only [List.map_map,Function.comp_def]
      have zero : ∀ word∈markedTowerSourceWordPermutations row.1,
          row.2/(markedTowerSourceWordPermutations row.1).length*(if word=wanted then 1 else 0)=0 := by
        intro word member
        have different : word≠wanted := by
          intro equal
          subst word
          have perm := (marked_tower_source_word_permutations_ENTIRE_member row.1 wanted).mp member
          have canonical := (marked_tower_source_R_sort_ENTIRE_permutation _ _).mpr perm.symm
          exact same ((sorted row inside).symm.trans canonical)
        simp only [ite_eq_right different,Int.mul_zero]
      rw [congrArg List.sum (List.map_congr_left zero),sum_map_zero_integer]
  rw [congrArg List.sum (List.map_congr_left rowLookup)]
  have mapped := marked_tower_source_table_ENTIRE_map_weights_lookup acc unique
    (fun value => value/(markedTowerSourceWordPermutations wanted).length) (Int.zero_ediv _)
    (markedTowerSourceRSortedKey wanted)
  unfold weightedTableLookup weightedTableObservation at mapped
  simp only [List.map_map,Function.comp_def] at mapped
  exact mapped

/-- The m=0 branch is the literal rejected k=m-1=-1 raw-level call. -/
noncomputable def markedTowerSourceRCold (vertices mu chi : Nat) : FiniteWeightedTable (List Nat) :=
  if vertices=0 then [] else markedTowerSourceRExpand (markedTowerSourceRAccumulator
    (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (vertices-1) mu chi false
      ⟨[],[],markedTowerAssemblyColdCache⟩).1)

section Physical
variable {V : Type u} {h : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors indexing in
theorem marked_tower_level_cold_R_ENTIRE_group_multiplicity
    (word : Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1)) :
    weightedTableLookup (markedTowerSourceRAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) false
        ⟨[],[],markedTowerAssemblyColdCache⟩).1)
      (markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word))=
      ((markedTowerSourceWordPermutations (markedTowerRootDegreeWordRaw word)).length : Int)*
        (levelRootNativeTableCoefficient listing.elements.length (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word : Int) := by
  have observed := marked_tower_level_cold_R_accumulator_ENTIRE_native_observation listing colors indexing
    (fun raw => if raw=markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word) then 1 else 0)
  exact observed.trans (marked_tower_native_R_ENTIRE_sorted_group _ _ _ word)

include colors indexing in
theorem marked_tower_level_cold_R_ENTIRE_group_divmod
    (word : Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1)) :
    let value := weightedTableLookup (markedTowerSourceRAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) false
        ⟨[],[],markedTowerAssemblyColdCache⟩).1)
      (markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word))
    let count : Int := (markedTowerSourceWordPermutations (markedTowerRootDegreeWordRaw word)).length
    value/count=(levelRootNativeTableCoefficient listing.elements.length (selectionSize listing.elements children)
      (selectionSize listing.elements marks) word : Int) ∧ value%count=0 := by
  dsimp only
  rw [marked_tower_level_cold_R_ENTIRE_group_multiplicity listing colors indexing]
  have nonzero : ((markedTowerSourceWordPermutations (markedTowerRootDegreeWordRaw word)).length : Int)≠0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (marked_tower_source_word_permutations_ENTIRE_positive _))
  exact ⟨Int.mul_ediv_cancel_left _ nonzero,Int.mul_emod_right _ _⟩

include colors indexing in
theorem marked_tower_level_cold_R_accumulator_ENTIRE_image :
    ∀ row∈markedTowerSourceRAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) false
        ⟨[],[],markedTowerAssemblyColdCache⟩).1,
      ∃ word : Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1),
        markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word)=row.1 := by
  unfold markedTowerSourceRAccumulator
  apply weighted_table_coalesce_key_property (fun raw =>
    ∃ word : Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1),
      markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word)=raw)
  apply weighted_table_pushforward_key_property
  intro row inside
  have correct := (marked_tower_level_assembly_cached_ENTIRE_cold_dictionary
    (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) false).1
  have coefficient := marked_tower_source_table_ENTIRE_entry_lookup _ correct.2.2 row inside
  have positive : 0<weightedTableLookup (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource [])
      (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children) false
      ⟨[],[],markedTowerAssemblyColdCache⟩).1 row.1 := by
    rw [coefficient]
    exact correct.1 row inside
  obtain ⟨graph,equal⟩ := (marked_tower_level_assembly_cached_ENTIRE_cold_original_support listing colors row.1).mp positive
  refine ⟨markedTowerActualRootDegreeWord listing indexing graph,?_⟩
  have coordinates := marked_tower_original_R_ENTIRE_raw_named_coordinate listing colors indexing graph
  rw [equal] at coordinates
  exact coordinates.symm

include colors indexing in
theorem marked_tower_level_cold_R_ENTIRE_native_getter
    (word : Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1)) :
    weightedTableLookup (markedTowerSourceRCold listing.elements.length
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) (markedTowerRootDegreeWordRaw word)=
      (levelRootNativeTableCoefficient listing.elements.length (selectionSize listing.elements children)
        (selectionSize listing.elements marks) word : Int) := by
  have nonempty : listing.elements.length≠0 := Nat.ne_of_gt (finite_listing_positive listing h)
  rw [markedTowerSourceRCold,ite_eq_right nonempty]
  have unique : ((markedTowerSourceRAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) false
        ⟨[],[],markedTowerAssemblyColdCache⟩).1).map Prod.fst).Nodup :=
    marked_tower_source_table_coalesce_ENTIRE_unique _
  rw [marked_tower_source_R_expand_ENTIRE_lookup _ unique ?_]
  · exact (marked_tower_level_cold_R_ENTIRE_group_divmod listing colors indexing word).1
  · intro row inside
    obtain ⟨named,same⟩ := marked_tower_level_cold_R_accumulator_ENTIRE_image listing colors indexing row inside
    rw [←same]
    exact (marked_tower_source_R_sort_ENTIRE_permutation _ _).mpr (List.mergeSort_perm _ _)

end Physical
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

section Physical
variable {V : Type u} {h : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors indexing in
theorem marked_tower_level_cold_R_ENTIRE_key_image :
    ∀ row∈markedTowerSourceRCold listing.elements.length
      (selectionSize listing.elements marks) (selectionSize listing.elements children),
      ∃ word : Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1),
        markedTowerRootDegreeWordRaw word=row.1 := by
  rw [markedTowerSourceRCold,ite_eq_right (Nat.ne_of_gt (finite_listing_positive listing h)),markedTowerSourceRExpand]
  apply weighted_table_coalesce_key_property (fun raw =>
    ∃ word : Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1),
      markedTowerRootDegreeWordRaw word=raw)
  intro row inside
  obtain ⟨source,member,emitted⟩ := List.mem_flatMap.mp inside
  obtain ⟨raw,permuted,rfl⟩ := List.mem_map.mp emitted
  obtain ⟨word,keyEq⟩ := marked_tower_level_cold_R_accumulator_ENTIRE_image listing colors indexing source member
  have perm := (marked_tower_source_word_permutations_ENTIRE_member source.1 raw).mp permuted
  have original : raw.Perm (markedTowerRootDegreeWordRaw word) :=
    perm.trans (keyEq ▸ List.mergeSort_perm (markedTowerRootDegreeWordRaw word) _)
  exact marked_tower_root_degree_word_ENTIRE_permutation_image word raw original

include colors indexing in
theorem marked_tower_level_cold_R_ENTIRE_native_observation (observe : List Nat → Int) :
    weightedTableObservation (markedTowerSourceRCold listing.elements.length
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) observe=
    ((levelRootNativeDegreeWordListing listing.elements.length (selectionSize listing.elements children)).elements.map
      (fun word => (levelRootNativeTableCoefficient listing.elements.length (selectionSize listing.elements children)
        (selectionSize listing.elements marks) word : Int)*observe (markedTowerRootDegreeWordRaw word))).sum := by
  let words := levelRootNativeDegreeWordListing listing.elements.length (selectionSize listing.elements children)
  have unique : (words.elements.map markedTowerRootDegreeWordRaw).Nodup := by
    apply nodup_map_on words.nodup
    intro first _ second _ same
    exact marked_tower_root_degree_word_ENTIRE_injective first second same
  have support : ∀ row∈markedTowerSourceRCold listing.elements.length
      (selectionSize listing.elements marks) (selectionSize listing.elements children),
      row.1∈words.elements.map markedTowerRootDegreeWordRaw := by
    intro row inside
    obtain ⟨word,same⟩ := marked_tower_level_cold_R_ENTIRE_key_image listing colors indexing row inside
    exact List.mem_map.mpr ⟨word,words.complete word,same⟩
  rw [weighted_table_supported_observation _ _ unique support]
  simp only [List.map_map,Function.comp_def]
  exact congrArg List.sum (List.map_congr_left (fun word _ =>
    congrArg (fun weight : Int => weight*observe (markedTowerRootDegreeWordRaw word))
      (marked_tower_level_cold_R_ENTIRE_native_getter listing colors indexing word)))

include colors indexing in
theorem marked_tower_level_cold_R_ENTIRE_original_observation (observe : List Nat → Int) :
    weightedTableObservation (markedTowerSourceRCold listing.elements.length
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) observe=
      ((levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none).elements.map
        (fun graph => observe (markedTowerRootDegreeWordRaw (markedTowerActualRootDegreeWord listing indexing graph)))).sum := by
  rw [marked_tower_level_cold_R_ENTIRE_native_observation listing colors indexing]
  symm
  have grouped := weighted_tag_grouping_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none).elements
    (levelRootNativeDegreeWordListing listing.elements.length (selectionSize listing.elements children))
    (markedTowerActualRootDegreeWord listing indexing) (fun _ => (1 : Int))
    (fun word => observe (markedTowerRootDegreeWordRaw word))
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  apply congrArg (fun n : Int => n*observe (markedTowerRootDegreeWordRaw word))
  have predicates : (fun graph : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) none =>
      markedTowerActualRootDegreeWord listing indexing graph=word)=
      LevelRootNamedChildInputSelection listing indexing word := by
    funext graph
    exact propext (marked_tower_actual_root_degree_word_ENTIRE_selection listing indexing graph word)
  have cardinal := level_root_named_input_native_count listing colors indexing word
  rw [←predicates] at cardinal
  have fiber := weighted_subtype_sum_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none)
    (fun graph => markedTowerActualRootDegreeWord listing indexing graph=word) (fun _ => (1 : Int))
  have constant := finite_listing_ones_integer
    (subtypeListing (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none)
      (fun graph => markedTowerActualRootDegreeWord listing indexing graph=word))
  apply Eq.trans _ (fiber.symm.trans (constant.trans (congrArg (fun n : Nat => (n : Int)) cardinal)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  by_cases same : markedTowerActualRootDegreeWord listing indexing graph=word
  · simp only [ite_eq_left same]
  · simp only [ite_eq_right same]

include colors indexing in
/-- ALL unbounded raw words count their complete original physical graph fiber. -/
theorem marked_tower_level_cold_R_ENTIRE_original_getter (wanted : List Nat) :
    weightedTableLookup (markedTowerSourceRCold listing.elements.length
      (selectionSize listing.elements marks) (selectionSize listing.elements children)) wanted=
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none)
      (fun graph => markedTowerRootDegreeWordRaw (markedTowerActualRootDegreeWord listing indexing graph)=wanted)⟩ : Int) := by
  have observed := marked_tower_level_cold_R_ENTIRE_original_observation listing colors indexing
    (fun key => if key=wanted then 1 else 0)
  have fiber := weighted_subtype_sum_integer
    (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none)
    (fun graph => markedTowerRootDegreeWordRaw (markedTowerActualRootDegreeWord listing indexing graph)=wanted)
    (fun _ => (1 : Int))
  exact observed.trans (fiber.symm.trans (finite_listing_ones_integer _))

include colors indexing in
/-- Every literal assertion over an actually visited accumulator row succeeds. -/
theorem marked_tower_level_cold_R_ENTIRE_all_row_divmod (row : List Nat × Int)
    (inside : row∈markedTowerSourceRAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) false
        ⟨[],[],markedTowerAssemblyColdCache⟩).1) :
    ∃ word : Fin (selectionSize listing.elements children) → Fin (listing.elements.length-1+1),
      markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word)=row.1 ∧
      row.2/(markedTowerSourceWordPermutations row.1).length=
        (levelRootNativeTableCoefficient listing.elements.length (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word : Int) ∧
      row.2%(markedTowerSourceWordPermutations row.1).length=0 := by
  obtain ⟨word,same⟩ := marked_tower_level_cold_R_accumulator_ENTIRE_image listing colors indexing row inside
  refine ⟨word,same,?_⟩
  have unique := marked_tower_source_table_coalesce_ENTIRE_unique
    (weightedTablePushforward markedTowerSourceRAccumulatorKey
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) false
        ⟨[],[],markedTowerAssemblyColdCache⟩).1)
  have value := marked_tower_source_table_ENTIRE_entry_lookup _ unique row inside
  have divided := marked_tower_level_cold_R_ENTIRE_group_divmod listing colors indexing word
  have count := marked_tower_source_word_permutations_ENTIRE_permutation_length
    (List.mergeSort_perm (markedTowerRootDegreeWordRaw word) (fun a b => decide (a≤b)))
  change (markedTowerSourceWordPermutations (markedTowerSourceRSortedKey (markedTowerRootDegreeWordRaw word))).length=_ at count
  rw [same] at count
  dsimp only at divided
  unfold markedTowerSourceRAccumulator at divided
  rw [same,value,←count] at divided
  exact divided
end Physical
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Literal cold R accumulation; m=0 rejects the signed raw size -1. -/
noncomputable def markedTowerSourceRColdAccumulator (vertices mu chi : Nat) : FiniteWeightedTable (List Nat) :=
  if vertices=0 then [] else markedTowerSourceRAccumulator
    (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (vertices-1) mu chi false
      ⟨[],[],markedTowerAssemblyColdCache⟩).1

theorem marked_tower_source_R_cold_ENTIRE_accumulator (vertices mu chi : Nat) :
    markedTowerSourceRCold vertices mu chi=markedTowerSourceRExpand (markedTowerSourceRColdAccumulator vertices mu chi) := by
  by_cases empty : vertices=0 <;> simp [markedTowerSourceRCold,markedTowerSourceRColdAccumulator,empty,markedTowerSourceRExpand,
    weightedTableCoalesce]

theorem marked_tower_source_R_cold_ENTIRE_zero (mu chi : Nat) : markedTowerSourceRCold 0 mu chi=[] := by
  rw [markedTowerSourceRCold,ite_eq_left rfl]

theorem marked_tower_source_R_cold_accumulator_ENTIRE_invalid (vertices mu chi : Nat)
    (invalid : ¬mu+chi≤vertices-1) : markedTowerSourceRColdAccumulator vertices mu chi=[] := by
  by_cases empty : vertices=0
  · rw [markedTowerSourceRColdAccumulator,ite_eq_left empty]
  · rw [markedTowerSourceRColdAccumulator,ite_eq_right empty,
      marked_tower_level_raw_cached_source_ENTIRE_invalid_miss
        (markedTowerAssemblyCachedSource []) (vertices-1) mu chi false _ rfl (by simp only [bitValue,Nat.add_zero]; exact invalid)]
    rfl

theorem marked_tower_source_R_cold_ENTIRE_invalid (vertices mu chi : Nat)
    (invalid : ¬mu+chi≤vertices-1) : markedTowerSourceRCold vertices mu chi=[] := by
  rw [marked_tower_source_R_cold_ENTIRE_accumulator,
    marked_tower_source_R_cold_accumulator_ENTIRE_invalid vertices mu chi invalid]
  rfl

/-- EVERY numeric budget, including zero m and every rejected budget. -/
theorem marked_tower_source_R_cold_ENTIRE_native_observation (vertices mu chi : Nat)
    (observe : List Nat → Int) :
    weightedTableObservation (markedTowerSourceRCold vertices mu chi) observe=
    ((levelRootNativeDegreeWordListing vertices chi).elements.map (fun word =>
      (levelRootNativeTableCoefficient vertices chi mu word : Int)*observe (markedTowerRootDegreeWordRaw word))).sum := by
  by_cases empty : vertices=0
  · subst vertices
    rw [marked_tower_source_R_cold_ENTIRE_zero]
    simp only [level_root_native_table_empty,Int.natCast_zero,Int.zero_mul,sum_map_zero_integer]
    rfl
  · by_cases guard : mu+chi≤vertices-1
    · let listing := levelNumericInputListing (vertices-1) mu chi false
      let indexing := (finLabelIso (level_numeric_input_child_count (vertices-1) mu chi false)).trans
        (levelCanonicalChildVertexLabels (vertices-1) mu chi false)
      have bound : mu+chi+bitValue false≤vertices-1 := by simpa only [bitValue,Nat.add_zero] using guard
      have size := level_numeric_input_parent_size (vertices-1) mu chi false bound
      have positive := finite_listing_positive listing (levelNumericInputEntry (vertices-1) mu chi false)
      have length : listing.elements.length=vertices := by
        change listing.elements.length-1=vertices-1 at size
        omega
      have result := marked_tower_level_cold_R_ENTIRE_native_observation listing
        (levelNumericInputColorSpec (vertices-1) mu chi false) indexing observe
      rw [length,level_numeric_input_mark_count,level_numeric_input_child_count] at result
      exact result
    · rw [marked_tower_source_R_cold_ENTIRE_invalid vertices mu chi guard]
      have zero : ∀ word : Fin chi → Fin (vertices-1+1),
          levelRootNativeTableCoefficient vertices chi mu word=0 :=
        fun word => level_root_native_table_invalid vertices chi mu word (by omega)
      simp only [zero,Int.natCast_zero,Int.zero_mul,sum_map_zero_integer]
      rfl

theorem marked_tower_source_R_cold_ENTIRE_native_getter (vertices mu chi : Nat)
    (word : Fin chi → Fin (vertices-1+1)) :
    weightedTableLookup (markedTowerSourceRCold vertices mu chi) (markedTowerRootDegreeWordRaw word)=
      (levelRootNativeTableCoefficient vertices chi mu word : Int) := by
  have source := marked_tower_source_R_cold_ENTIRE_native_observation vertices mu chi
    (fun key => if key=markedTowerRootDegreeWordRaw word then 1 else 0)
  refine source.trans ?_
  have point : ∀ candidate : Fin chi → Fin (vertices-1+1),
      (levelRootNativeTableCoefficient vertices chi mu candidate : Int)*
        (if markedTowerRootDegreeWordRaw candidate=markedTowerRootDegreeWordRaw word then 1 else 0)=
      if candidate=word then (levelRootNativeTableCoefficient vertices chi mu word : Int) else 0 := by
    intro candidate
    by_cases same : candidate=word
    · subst candidate; simp
    · have different : markedTowerRootDegreeWordRaw candidate≠markedTowerRootDegreeWordRaw word :=
        fun equal => same (marked_tower_root_degree_word_ENTIRE_injective _ _ equal)
      simp only [ite_eq_right different,ite_eq_right same,Int.mul_zero]
  rw [congrArg List.sum (List.map_congr_left (fun candidate _ => point candidate))]
  exact sum_map_single_integer (levelRootNativeDegreeWordListing vertices chi).nodup word
    ((levelRootNativeDegreeWordListing vertices chi).complete word) _

/-- The exact source assertion over EVERY actually visited cold R row. -/
theorem marked_tower_source_R_cold_ENTIRE_all_assertions (vertices mu chi : Nat) :
    ∀ row∈markedTowerSourceRColdAccumulator vertices mu chi,
      row.2%(markedTowerSourceWordPermutations row.1).length=0 := by
  by_cases empty : vertices=0
  · rw [markedTowerSourceRColdAccumulator,ite_eq_left empty]
    intro row inside; cases inside
  · by_cases guard : mu+chi≤vertices-1
    · let listing := levelNumericInputListing (vertices-1) mu chi false
      let indexing := (finLabelIso (level_numeric_input_child_count (vertices-1) mu chi false)).trans
        (levelCanonicalChildVertexLabels (vertices-1) mu chi false)
      have bound : mu+chi+bitValue false≤vertices-1 := by simpa only [bitValue,Nat.add_zero] using guard
      have size := level_numeric_input_parent_size (vertices-1) mu chi false bound
      have positive := finite_listing_positive listing (levelNumericInputEntry (vertices-1) mu chi false)
      have length : listing.elements.length=vertices := by
        change listing.elements.length-1=vertices-1 at size
        omega
      have result := marked_tower_level_cold_R_ENTIRE_all_row_divmod listing
        (levelNumericInputColorSpec (vertices-1) mu chi false) indexing
      rw [length,level_numeric_input_mark_count,level_numeric_input_child_count] at result
      rw [markedTowerSourceRColdAccumulator,ite_eq_right empty]
      intro row inside
      obtain ⟨_,_,_,remainder⟩ := result row inside
      exact remainder
    · rw [marked_tower_source_R_cold_accumulator_ENTIRE_invalid vertices mu chi guard]
      intro row inside; cases inside

/-- Omitting native zero coefficients preserves EVERY signed R observation. -/
theorem marked_tower_source_R_cold_ENTIRE_sparse_native_observation (vertices mu chi : Nat)
    (observe : List Nat → Int) :
    weightedTableObservation (markedTowerSourceRCold vertices mu chi) observe=
      ((levelRootNativeSparseTable vertices chi mu).map
        (fun row => (row.2 : Int)*observe (markedTowerRootDegreeWordRaw row.1))).sum := by
  rw [marked_tower_source_R_cold_ENTIRE_native_observation]
  symm
  unfold levelRootNativeSparseTable
  rw [filtered_weighted_sum_integer]
  have drop : ∀ row : (Fin chi → Fin (vertices-1+1))×Nat,
      (if row.2≠0 then (row.2 : Int)*observe (markedTowerRootDegreeWordRaw row.1) else 0)=
        (row.2 : Int)*observe (markedTowerRootDegreeWordRaw row.1) := by
    intro row
    by_cases zero : row.2=0 <;> simp [zero]
  simp only [drop,levelRootNativeTable,List.map_map,Function.comp_def]

/-- ALL unbounded raw degree words, with no length or degree-bound premise. -/
theorem marked_tower_source_R_cold_ENTIRE_raw_getter (vertices mu chi : Nat) (wanted : List Nat) :
    weightedTableLookup (markedTowerSourceRCold vertices mu chi) wanted=
      ((levelRootNativeSparseTable vertices chi mu).map (fun row =>
        (row.2 : Int)*(if markedTowerRootDegreeWordRaw row.1=wanted then 1 else 0))).sum :=
  marked_tower_source_R_cold_ENTIRE_sparse_native_observation vertices mu chi _

/-- The production root's actual sparse R child-degree table is now supplied
    by literal cold level/assembly/ordered execution. -/
theorem marked_tower_source_R_cold_ENTIRE_root_production_observation (sigma sing j : Nat)
    (observe : List Nat → Int) :
    weightedTableObservation (markedTowerSourceRCold (sing+sigma+j+1) sigma j) observe=
      ((markedTowerNativeRootDegreeTable sigma sing j).map
        (fun row => (row.2 : Int)*observe row.1)).sum := by
  rw [marked_tower_source_R_cold_ENTIRE_sparse_native_observation]
  simp only [markedTowerNativeRootDegreeTable,List.map_map,Function.comp_def,markedTowerRootDegreeWordRaw,
    finListing,List.finRange,List.map_ofFn]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_source_R_cold_ENTIRE_unique (vertices mu chi : Nat) :
    ((markedTowerSourceRCold vertices mu chi).map Prod.fst).Nodup := by
  rw [marked_tower_source_R_cold_ENTIRE_accumulator]
  exact marked_tower_source_table_coalesce_ENTIRE_unique _

theorem marked_tower_source_R_cold_accumulator_ENTIRE_positive (vertices mu chi : Nat) :
    ∀ row∈markedTowerSourceRColdAccumulator vertices mu chi,0<row.2 := by
  by_cases empty : vertices=0
  · rw [markedTowerSourceRColdAccumulator,ite_eq_left empty]
    intro row inside; cases inside
  · rw [markedTowerSourceRColdAccumulator,ite_eq_right empty]
    apply marked_tower_source_table_coalesce_ENTIRE_positive
    intro row inside
    obtain ⟨original,member,rfl⟩ := List.mem_map.mp inside
    exact (marked_tower_level_assembly_cached_ENTIRE_cold_dictionary (vertices-1) mu chi false).1.1 original member

section Physical
variable {V : Type u} {h : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})

include colors indexing in
theorem marked_tower_level_cold_R_ENTIRE_positive :
    ∀ row∈markedTowerSourceRCold listing.elements.length
      (selectionSize listing.elements marks) (selectionSize listing.elements children),0<row.2 := by
  have nonempty : listing.elements.length≠0 := Nat.ne_of_gt (finite_listing_positive listing h)
  rw [markedTowerSourceRCold,ite_eq_right nonempty]
  apply marked_tower_source_table_coalesce_ENTIRE_positive
  intro row inside
  obtain ⟨source,member,emitted⟩ := List.mem_flatMap.mp inside
  obtain ⟨word,_,rfl⟩ := List.mem_map.mp emitted
  obtain ⟨named,same,divided,_⟩ := marked_tower_level_cold_R_ENTIRE_all_row_divmod listing colors indexing source member
  change 0<source.2/(markedTowerSourceWordPermutations source.1).length
  rw [divided]
  have mult := marked_tower_level_cold_R_ENTIRE_group_multiplicity listing colors indexing named
  rw [same] at mult
  have unique := marked_tower_source_table_coalesce_ENTIRE_unique
    (weightedTablePushforward markedTowerSourceRAccumulatorKey
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) false
        ⟨[],[],markedTowerAssemblyColdCache⟩).1)
  have value := marked_tower_source_table_ENTIRE_entry_lookup _ unique source member
  unfold markedTowerSourceRAccumulator at mult
  rw [value] at mult
  have positive := marked_tower_source_R_cold_accumulator_ENTIRE_positive listing.elements.length
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
  rw [markedTowerSourceRColdAccumulator,ite_eq_right nonempty] at positive
  have sourcePositive := positive source member
  have nonzero : levelRootNativeTableCoefficient listing.elements.length
      (selectionSize listing.elements children) (selectionSize listing.elements marks) named≠0 := by
    intro zero
    rw [zero,Int.natCast_zero,Int.mul_zero] at mult
    omega
  exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero nonzero)
end Physical

theorem marked_tower_source_R_cold_ENTIRE_positive (vertices mu chi : Nat) :
    ∀ row∈markedTowerSourceRCold vertices mu chi,0<row.2 := by
  by_cases empty : vertices=0
  · subst vertices
    rw [marked_tower_source_R_cold_ENTIRE_zero]
    intro row inside; cases inside
  · by_cases guard : mu+chi≤vertices-1
    · let listing := levelNumericInputListing (vertices-1) mu chi false
      let indexing := (finLabelIso (level_numeric_input_child_count (vertices-1) mu chi false)).trans
        (levelCanonicalChildVertexLabels (vertices-1) mu chi false)
      have bound : mu+chi+bitValue false≤vertices-1 := by simpa only [bitValue,Nat.add_zero] using guard
      have size := level_numeric_input_parent_size (vertices-1) mu chi false bound
      have positive := finite_listing_positive listing (levelNumericInputEntry (vertices-1) mu chi false)
      have length : listing.elements.length=vertices := by
        change listing.elements.length-1=vertices-1 at size
        omega
      have result := marked_tower_level_cold_R_ENTIRE_positive listing
        (levelNumericInputColorSpec (vertices-1) mu chi false) indexing
      rw [length,level_numeric_input_mark_count,level_numeric_input_child_count] at result
      exact result
    · rw [marked_tower_source_R_cold_ENTIRE_invalid vertices mu chi guard]
      intro row inside; cases inside

/-- Exact literal R rows for ALL budgets and ALL unbounded named degree words. -/
theorem marked_tower_source_R_cold_ENTIRE_row_iff (vertices mu chi : Nat)
    (wanted : List Nat) (value : Int) :
    (wanted,value)∈markedTowerSourceRCold vertices mu chi ↔
      value=((levelRootNativeSparseTable vertices chi mu).map (fun row =>
        (row.2 : Int)*(if markedTowerRootDegreeWordRaw row.1=wanted then 1 else 0))).sum ∧ 0<value := by
  rw [marked_tower_source_table_ENTIRE_row_iff _
    (marked_tower_source_R_cold_ENTIRE_unique vertices mu chi)
    (marked_tower_source_R_cold_ENTIRE_positive vertices mu chi),
    marked_tower_source_R_cold_ENTIRE_raw_getter]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Literal signed R dictionary traversal, retaining the child-before-tail W cache. -/
noncomputable def markedTowerSourceRootRTraversal (parent remaining proper free : Nat) :
    FiniteWeightedTable (List Nat) → MarkedTowerWCache → Int×MarkedTowerWCache
  | [],cache => (0,cache)
  | entry::entries,cache =>
    let children := markedTowerWCachedChildrenDictionary (markedTowerWCachedFuel parent) 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache
    let tail := markedTowerSourceRootRTraversal parent remaining proper free entries children.2
    (entry.2*standaloneCfgDictionaryRead children.1 (fun i => Fin.elim0 i)+tail.1,tail.2)

theorem marked_tower_source_root_ENTIRE_R_traversal (parent remaining proper free : Nat)
    (small : remaining<parent) (entries : FiniteWeightedTable (List Nat))
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerSourceRootRTraversal parent remaining proper free entries cache
    run.1=weightedTableObservation entries (fun degrees => standaloneCfgDictionaryRead
      (markedTowerNativeChildrenDictionary 0 (degrees.map (fun t => (t,false))) remaining proper free)
        (fun i => Fin.elim0 i)) ∧ MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  induction entries generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons entry entries ih =>
    have children := marked_tower_native_ENTIRE_root_children_shared_W_execution
      parent remaining proper free small entry.1 cache models
    let childRun := markedTowerWCachedChildrenDictionary (markedTowerWCachedFuel parent) 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache
    have tail := ih childRun.2 children.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (children.2.2 member)⟩
    change entry.2*standaloneCfgDictionaryRead childRun.1 (fun i => Fin.elim0 i)+_=_
    rw [tail.1,children.1,marked_tower_native_root_ENTIRE_children_recursive_production_read
      parent remaining proper free small entry.1]
    rfl

/-- Root group fed by literal cold level/assembly/ordered R execution. -/
noncomputable def markedTowerSourceColdRootGroup (plain proper sigma sing j : Nat)
    (cache : MarkedTowerWCache) : Int×MarkedTowerWCache :=
  if MarkedTowerNativeRootEarlyRejected plain proper sigma sing j then (0,cache) else
  let run := markedTowerSourceRootRTraversal (plain+proper+1) (plain+proper-sigma-sing)
    (proper-sigma) (plain-sing) (markedTowerSourceRCold (sing+sigma+j+1) sigma j) cache
  (((Binomial plain sing*Binomial proper sigma : Nat) : Int)*run.1,run.2)

/-- The complete cold R dictionary replaces the former native R-table input;
    every child still runs against the preceding child's updated W cache. -/
theorem marked_tower_source_root_ENTIRE_cold_R_group_execution
    (plain proper sigma sing j : Nat) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerSourceColdRootGroup plain proper sigma sing j cache
    run.1=markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  unfold markedTowerSourceColdRootGroup
  by_cases rejected : MarkedTowerNativeRootEarlyRejected plain proper sigma sing j
  · rw [ite_eq_left rejected]
    exact ⟨(marked_tower_native_root_ENTIRE_key_first_early_rejection plain proper sigma sing j rejected).symm,
      models,fun _ member => member⟩
  · rw [ite_eq_right rejected]
    have traversal := marked_tower_source_root_ENTIRE_R_traversal
      (plain+proper+1) (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (by omega)
      (markedTowerSourceRCold (sing+sigma+j+1) sigma j) cache models
    refine ⟨?_,traversal.2⟩
    change ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*_=_
    rw [traversal.1,marked_tower_source_R_cold_ENTIRE_root_production_observation]
    rfl

/-- All source-ordered groups, dividing only after each complete R accumulation. -/
noncomputable def markedTowerSourceColdRootGroups (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerWCache → Nat×MarkedTowerWCache
  | [],cache => (0,cache)
  | group::groups,cache =>
    let run := markedTowerSourceColdRootGroup plain proper group.1 group.2.2 group.2.1 cache
    let tail := markedTowerSourceColdRootGroups plain proper groups run.2
    ((run.1/(Factorial group.2.1 : Int)).toNat+tail.1,tail.2)

theorem marked_tower_source_root_ENTIRE_cold_R_groups_execution (plain proper : Nat)
    (groups : List (Nat×Nat×Nat)) (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let run := markedTowerSourceColdRootGroups plain proper groups cache
    run.1=(markedTowerWCachedRootGroups plain proper groups cache).1 ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  induction groups generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons group groups ih =>
    have head := marked_tower_source_root_ENTIRE_cold_R_group_execution
      plain proper group.1 group.2.2 group.2.1 cache models
    have oldHead := marked_tower_native_root_ENTIRE_group_shared_execution
      plain proper group.1 group.2.2 group.2.1 cache models
    let headRun := markedTowerSourceColdRootGroup plain proper group.1 group.2.2 group.2.1 cache
    let oldRun := markedTowerWCachedRootGroup plain proper group.1 group.2.2 group.2.1 cache
    have tail := ih headRun.2 head.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (head.2.2 member)⟩
    change (headRun.1/(Factorial group.2.1 : Int)).toNat+_=
      (oldRun.1/(Factorial group.2.1 : Int)).toNat+_
    rw [head.1,oldHead.1,tail.1]
    -- Cache values can differ because the R traversal orders can differ.
    -- Use the complete group value theorem at both modeled caches.
    have sameTail : ∀ (rest : List (Nat×Nat×Nat)) (a b : MarkedTowerWCache),
        MarkedTowerWCacheModels a → MarkedTowerWCacheModels b →
        (markedTowerWCachedRootGroups plain proper rest a).1=
          (markedTowerWCachedRootGroups plain proper rest b).1 := by
      intro rest
      induction rest with
      | nil => intros; rfl
      | cons first rest sub =>
        intro a b am bm
        have ah := marked_tower_native_root_ENTIRE_group_shared_execution plain proper first.1 first.2.2 first.2.1 a am
        have bh := marked_tower_native_root_ENTIRE_group_shared_execution plain proper first.1 first.2.2 first.2.1 b bm
        change (_/(Factorial first.2.1 : Int)).toNat+_=(_/(Factorial first.2.1 : Int)).toNat+_
        rw [ah.1,bh.1,sub _ _ ah.2.1 bh.2.1]
    exact congrArg (fun value => _+value) (sameTail groups headRun.2 oldRun.2 head.2.1 oldHead.2.1)

/-- The ENTIRE original physical root graph census now uses actual cold R
    assembly, ordered expansion and every shared-cache child call. -/
theorem marked_tower_source_root_ENTIRE_cold_R_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerWCache) (models : MarkedTowerWCacheModels cache) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerSourceColdRootGroups plain proper (markedTowerNativeRootGroups plain proper) cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerWCacheModels run.2 ∧ cache ⊆ run.2 := by
  have run := marked_tower_source_root_ENTIRE_cold_R_groups_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length
    (markedTowerNativeRootGroups
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length) cache models
  have original := marked_tower_original_root_ENTIRE_graph_census_shared_parent_execution vertices header marks cache models
  exact ⟨run.1.trans original.1,run.2⟩

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_source_table_ENTIRE_key_row_iff {K : Type u} [DecidableEq K]
    (table : FiniteWeightedTable K) (unique : (table.map Prod.fst).Nodup) (wanted : K) (value : Int) :
    (wanted,value)∈table ↔ wanted∈table.map Prod.fst ∧ value=weightedTableLookup table wanted := by
  constructor
  · intro member
    exact ⟨List.mem_map.mpr ⟨(wanted,value),member,rfl⟩,
      (marked_tower_source_table_ENTIRE_entry_lookup table unique _ member).symm⟩
  · rintro ⟨member,getter⟩
    obtain ⟨row,inside,same⟩ := List.mem_map.mp member
    have exactValue := marked_tower_source_table_ENTIRE_entry_lookup table unique row inside
    rw [same] at exactValue
    have pair : row=(wanted,value) := Prod.ext same (exactValue.symm.trans getter.symm)
    exact pair ▸ inside

theorem marked_tower_source_table_ENTIRE_key_lookup_permutation {K : Type u} [DecidableEq K]
    (first second : FiniteWeightedTable K) (firstUnique : (first.map Prod.fst).Nodup)
    (secondUnique : (second.map Prod.fst).Nodup)
    (keys : ∀ key,key∈first.map Prod.fst ↔ key∈second.map Prod.fst)
    (same : ∀ key,weightedTableLookup first key=weightedTableLookup second key) : first.Perm second := by
  have a : first.Nodup := List.Pairwise.of_map Prod.fst (fun a b different equal => different (congrArg Prod.fst equal)) firstUnique
  have b : second.Nodup := List.Pairwise.of_map Prod.fst (fun a b different equal => different (congrArg Prod.fst equal)) secondUnique
  apply (List.perm_ext_iff_of_nodup a b).mpr
  intro row
  rw [marked_tower_source_table_ENTIRE_key_row_iff first firstUnique,
    marked_tower_source_table_ENTIRE_key_row_iff second secondUnique,keys,same]

theorem marked_tower_source_table_ENTIRE_positive_permutation {K : Type u} [DecidableEq K]
    (first second : FiniteWeightedTable K) (firstUnique : (first.map Prod.fst).Nodup)
    (secondUnique : (second.map Prod.fst).Nodup)
    (firstPositive : ∀ row∈first,0<row.2) (secondPositive : ∀ row∈second,0<row.2)
    (same : ∀ key,weightedTableLookup first key=weightedTableLookup second key) : first.Perm second := by
  have a : first.Nodup := List.Pairwise.of_map Prod.fst (fun a b different equal => different (congrArg Prod.fst equal)) firstUnique
  have b : second.Nodup := List.Pairwise.of_map Prod.fst (fun a b different equal => different (congrArg Prod.fst equal)) secondUnique
  apply (List.perm_ext_iff_of_nodup a b).mpr
  intro row
  rw [marked_tower_source_table_ENTIRE_row_iff first firstUnique firstPositive,
    marked_tower_source_table_ENTIRE_row_iff second secondUnique secondPositive,same]

theorem marked_tower_source_table_ENTIRE_permutation_observation {K : Type u}
    (first second : FiniteWeightedTable K) (same : first.Perm second) (observe : K → Int) :
    weightedTableObservation first observe=weightedTableObservation second observe :=
  permutation_sum_integer (same.map (fun row => row.2*observe row.1))

theorem marked_tower_source_table_insert_ENTIRE_keys {K : Type u} [DecidableEq K]
    (added : K×Int) (table : FiniteWeightedTable K) (key : K) :
    key∈(weightedTableInsert added table).map Prod.fst ↔ key=added.1 ∨ key∈table.map Prod.fst := by
  induction table with
  | nil => simp [weightedTableInsert]
  | cons head tail ih =>
    by_cases same : head.1=added.1
    · simp only [weightedTableInsert,ite_eq_left same,List.map_cons,List.mem_cons]
      rw [same]
      simp only [←or_assoc,or_self]
    · simp only [weightedTableInsert,ite_eq_right same,List.map_cons,List.mem_cons,ih]
      exact or_left_comm

theorem marked_tower_source_table_coalesce_ENTIRE_keys {K : Type u} [DecidableEq K]
    (table : FiniteWeightedTable K) (key : K) :
    key∈(weightedTableCoalesce table).map Prod.fst ↔ key∈table.map Prod.fst := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    rw [weightedTableCoalesce,marked_tower_source_table_insert_ENTIRE_keys,ih]
    simp only [List.map_cons,List.mem_cons]

theorem marked_tower_source_table_coalesce_ENTIRE_permutation {K : Type u} [DecidableEq K]
    (first second : FiniteWeightedTable K) (same : first.Perm second) :
    (weightedTableCoalesce first).Perm (weightedTableCoalesce second) := by
  apply marked_tower_source_table_ENTIRE_key_lookup_permutation _ _
    (marked_tower_source_table_coalesce_ENTIRE_unique first)
    (marked_tower_source_table_coalesce_ENTIRE_unique second)
  · intro key
    rw [marked_tower_source_table_coalesce_ENTIRE_keys,marked_tower_source_table_coalesce_ENTIRE_keys]
    exact (same.map Prod.fst).mem_iff
  · intro key
    change weightedTableObservation (weightedTableCoalesce first) _=weightedTableObservation (weightedTableCoalesce second) _
    rw [weighted_table_coalesce_observation,weighted_table_coalesce_observation]
    exact marked_tower_source_table_ENTIRE_permutation_observation first second same _

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerLevelSourceCache := MarkedTowerLevelRawCache MarkedTowerAssemblyCache
abbrev MarkedTowerLevelSourceCacheModels := MarkedTowerLevelRawCacheModels MarkedTowerAssemblyCacheModels

theorem marked_tower_level_assembly_cached_ENTIRE_warm_dictionary (size mu chi : Nat) (present : Bool)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) :
    MarkedTowerLevelRawTableCorrect (size,mu,chi,present)
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi present cache).1 ∧
    MarkedTowerLevelSourceCacheModels
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi present cache).2 :=
  marked_tower_level_raw_cached_source_ENTIRE_dictionary MarkedTowerAssemblyCacheModels
    (markedTowerAssemblyCachedSource [])
    (marked_tower_assembly_cached_source_ENTIRE_callback [] (marked_tower_source_memo_ENTIRE_empty _))
    size mu chi present cache valid

/-- Literal warm and cold dictionaries have the same complete key/weight stock;
    insertion order and cache contents are not identified. -/
theorem marked_tower_level_assembly_cached_ENTIRE_warm_cold_permutation (size mu chi : Nat) (present : Bool)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) :
    (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi present cache).1.Perm
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi present
        ⟨[],[],markedTowerAssemblyColdCache⟩).1 := by
  have warm := marked_tower_level_assembly_cached_ENTIRE_warm_dictionary size mu chi present cache valid
  have cold := marked_tower_level_assembly_cached_ENTIRE_cold_dictionary size mu chi present
  exact marked_tower_source_table_ENTIRE_positive_permutation _ _ warm.1.2.2 cold.1.2.2 warm.1.1 cold.1.1
    (fun key => (warm.1.2.1 key).trans (cold.1.2.1 key).symm)

theorem marked_tower_source_R_accumulator_ENTIRE_permutation
    (first second : FiniteWeightedTable MarkedTowerLevelLiteralParentKey) (same : first.Perm second) :
    (markedTowerSourceRAccumulator first).Perm (markedTowerSourceRAccumulator second) :=
  marked_tower_source_table_coalesce_ENTIRE_permutation _ _ (same.map (fun row : MarkedTowerLevelLiteralParentKey×Int => (markedTowerSourceRAccumulatorKey row.1,row.2)))

theorem marked_tower_source_M_accumulator_ENTIRE_permutation
    (first second : FiniteWeightedTable MarkedTowerLevelLiteralParentKey) (same : first.Perm second) :
    (markedTowerSourceMAccumulator first).Perm (markedTowerSourceMAccumulator second) :=
  marked_tower_source_table_coalesce_ENTIRE_permutation _ _ (same.map (fun row : MarkedTowerLevelLiteralParentKey×Int => (markedTowerSourceMAccumulatorKey row.1,row.2)))

theorem marked_tower_source_R_expand_ENTIRE_permutation
    (first second : FiniteWeightedTable (List Nat)) (same : first.Perm second) :
    (markedTowerSourceRExpand first).Perm (markedTowerSourceRExpand second) :=
  marked_tower_source_table_coalesce_ENTIRE_permutation _ _ (same.flatMap_right _)

theorem marked_tower_source_M_expand_ENTIRE_permutation
    (first second : FiniteWeightedTable MarkedTowerNativeMKey) (same : first.Perm second) :
    (markedTowerSourceMExpand first).Perm (markedTowerSourceMExpand second) :=
  marked_tower_source_table_coalesce_ENTIRE_permutation _ _ (same.flatMap_right _)

/-- Actual positive-order R call: its m is size+1, so the raw query is size.
    Every original root call has this form; m=0's signed negative cache key is
    not represented by this positive-order interface. -/
noncomputable def markedTowerSourceRCached (size mu chi : Nat) (cache : MarkedTowerLevelSourceCache) :
    FiniteWeightedTable (List Nat)×MarkedTowerLevelSourceCache :=
  let run := markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi false cache
  (markedTowerSourceRExpand (markedTowerSourceRAccumulator run.1),run.2)

noncomputable def markedTowerSourceMCached (size mu chi : Nat) (cache : MarkedTowerLevelSourceCache) :
    FiniteWeightedTable MarkedTowerNativeMKey×MarkedTowerLevelSourceCache :=
  let run := markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi true cache
  (markedTowerSourceMExpand (markedTowerSourceMAccumulator run.1),run.2)

noncomputable def markedTowerSourceMFullCached (size mu chi : Nat) (cache : MarkedTowerLevelSourceCache) :
    FiniteWeightedTable MarkedTowerNativeMKey×MarkedTowerLevelSourceCache :=
  let run := markedTowerSourceMCached size mu chi cache
  (weightedTableCoalesce (weightedTablePushforward markedTowerSourceMFullKey run.1),run.2)

theorem marked_tower_source_R_cached_ENTIRE_dictionary (size mu chi : Nat)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) :
    (markedTowerSourceRCached size mu chi cache).1.Perm (markedTowerSourceRCold (size+1) mu chi) ∧
      MarkedTowerLevelSourceCacheModels (markedTowerSourceRCached size mu chi cache).2 := by
  have raw := marked_tower_level_assembly_cached_ENTIRE_warm_dictionary size mu chi false cache valid
  have perm := marked_tower_source_R_expand_ENTIRE_permutation _ _
    (marked_tower_source_R_accumulator_ENTIRE_permutation _ _
      (marked_tower_level_assembly_cached_ENTIRE_warm_cold_permutation size mu chi false cache valid))
  refine ⟨?_,raw.2⟩
  simpa only [markedTowerSourceRCached,markedTowerSourceRCold,Nat.add_sub_cancel,
    Nat.succ_ne_zero,ite_false] using perm

theorem marked_tower_source_M_cached_ENTIRE_dictionary (size mu chi : Nat)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) :
    (markedTowerSourceMCached size mu chi cache).1.Perm (markedTowerSourceMCold size mu chi) ∧
      MarkedTowerLevelSourceCacheModels (markedTowerSourceMCached size mu chi cache).2 := by
  have raw := marked_tower_level_assembly_cached_ENTIRE_warm_dictionary size mu chi true cache valid
  exact ⟨marked_tower_source_M_expand_ENTIRE_permutation _ _
    (marked_tower_source_M_accumulator_ENTIRE_permutation _ _
      (marked_tower_level_assembly_cached_ENTIRE_warm_cold_permutation size mu chi true cache valid)),raw.2⟩

theorem marked_tower_source_M_full_cached_ENTIRE_dictionary (size mu chi : Nat)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) :
    (markedTowerSourceMFullCached size mu chi cache).1.Perm (markedTowerSourceMFullCold size mu chi) ∧
      MarkedTowerLevelSourceCacheModels (markedTowerSourceMFullCached size mu chi cache).2 := by
  have reduced := marked_tower_source_M_cached_ENTIRE_dictionary size mu chi cache valid
  exact ⟨marked_tower_source_table_coalesce_ENTIRE_permutation _ _
    (reduced.1.map (fun row : MarkedTowerNativeMKey×Int => (markedTowerSourceMFullKey row.1,row.2))),reduced.2⟩

/-- EVERY literal R division assertion succeeds at an arbitrary modeled warm cache. -/
theorem marked_tower_source_R_cached_ENTIRE_all_assertions (size mu chi : Nat)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) :
    ∀ row∈markedTowerSourceRAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi false cache).1,
      row.2%(markedTowerSourceWordPermutations row.1).length=0 := by
  have perm := marked_tower_source_R_accumulator_ENTIRE_permutation _ _
    (marked_tower_level_assembly_cached_ENTIRE_warm_cold_permutation size mu chi false cache valid)
  have cold := marked_tower_source_R_cold_ENTIRE_all_assertions (size+1) mu chi
  simp only [markedTowerSourceRColdAccumulator,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at cold
  intro row inside
  exact cold row (perm.mem_iff.mp inside)

theorem marked_tower_source_M_cached_ENTIRE_all_assertions (size mu chi : Nat)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) :
    ∀ row∈markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi true cache).1,
      row.2%(markedTowerSourceWordPermutations row.1.2).length=0 := by
  have perm := marked_tower_source_M_accumulator_ENTIRE_permutation _ _
    (marked_tower_level_assembly_cached_ENTIRE_warm_cold_permutation size mu chi true cache valid)
  intro row inside
  exact marked_tower_source_M_cold_ENTIRE_all_assertions size mu chi row (perm.mem_iff.mp inside)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

/-- R's first field is the actual raw size, so its physical order is size+1. -/
inductive MarkedTowerSourceLevelRequest where
  | root (size mu chi : Nat)
  | reduced (size mu chi : Nat)
  | full (size mu chi : Nat)

abbrev MarkedTowerSourceLevelResponse :=
  Sum (FiniteWeightedTable (List Nat)) (FiniteWeightedTable MarkedTowerNativeMKey)

def MarkedTowerSourceLevelResponsePerm : MarkedTowerSourceLevelResponse → MarkedTowerSourceLevelResponse → Prop
  | .inl first,.inl second => first.Perm second
  | .inr first,.inr second => first.Perm second
  | _,_ => False

def MarkedTowerSourceLevelResponsesPerm : List MarkedTowerSourceLevelResponse → List MarkedTowerSourceLevelResponse → Prop
  | [],[] => True
  | first::rest,second::tail => MarkedTowerSourceLevelResponsePerm first second ∧
      MarkedTowerSourceLevelResponsesPerm rest tail
  | _,_ => False

noncomputable def markedTowerSourceLevelQuery (request : MarkedTowerSourceLevelRequest)
    (cache : MarkedTowerLevelSourceCache) : MarkedTowerSourceLevelResponse×MarkedTowerLevelSourceCache :=
  match request with
  | .root size mu chi => let run := markedTowerSourceRCached size mu chi cache; (.inl run.1,run.2)
  | .reduced size mu chi => let run := markedTowerSourceMCached size mu chi cache; (.inr run.1,run.2)
  | .full size mu chi => let run := markedTowerSourceMFullCached size mu chi cache; (.inr run.1,run.2)

noncomputable def markedTowerSourceLevelColdResponse : MarkedTowerSourceLevelRequest → MarkedTowerSourceLevelResponse
  | .root size mu chi => .inl (markedTowerSourceRCold (size+1) mu chi)
  | .reduced size mu chi => .inr (markedTowerSourceMCold size mu chi)
  | .full size mu chi => .inr (markedTowerSourceMFullCold size mu chi)

def MarkedTowerSourceLevelQueryAssertions (request : MarkedTowerSourceLevelRequest)
    (cache : MarkedTowerLevelSourceCache) : Prop :=
  match request with
  | .root size mu chi => ∀ row∈markedTowerSourceRAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi false cache).1,
      row.2%(markedTowerSourceWordPermutations row.1).length=0
  | .reduced size mu chi | .full size mu chi => ∀ row∈markedTowerSourceMAccumulator
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi true cache).1,
      row.2%(markedTowerSourceWordPermutations row.1.2).length=0

/-- ALL three actual wrappers share one lvl/mapped/asm/dptree state. -/
theorem marked_tower_source_level_query_ENTIRE_dictionary (request : MarkedTowerSourceLevelRequest)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) :
    MarkedTowerSourceLevelResponsePerm (markedTowerSourceLevelQuery request cache).1
      (markedTowerSourceLevelColdResponse request) ∧
    MarkedTowerLevelSourceCacheModels (markedTowerSourceLevelQuery request cache).2 ∧
    MarkedTowerSourceLevelQueryAssertions request cache := by
  cases request with
  | root size mu chi =>
    have run := marked_tower_source_R_cached_ENTIRE_dictionary size mu chi cache valid
    exact ⟨run.1,run.2,marked_tower_source_R_cached_ENTIRE_all_assertions size mu chi cache valid⟩
  | reduced size mu chi =>
    have run := marked_tower_source_M_cached_ENTIRE_dictionary size mu chi cache valid
    exact ⟨run.1,run.2,marked_tower_source_M_cached_ENTIRE_all_assertions size mu chi cache valid⟩
  | full size mu chi =>
    have run := marked_tower_source_M_full_cached_ENTIRE_dictionary size mu chi cache valid
    exact ⟨run.1,run.2,marked_tower_source_M_cached_ENTIRE_all_assertions size mu chi cache valid⟩

noncomputable def markedTowerSourceLevelRequests : List MarkedTowerSourceLevelRequest →
    MarkedTowerLevelSourceCache → List MarkedTowerSourceLevelResponse×MarkedTowerLevelSourceCache
  | [],cache => ([],cache)
  | request::requests,cache =>
    let head := markedTowerSourceLevelQuery request cache
    let tail := markedTowerSourceLevelRequests requests head.2
    (head.1::tail.1,tail.2)

noncomputable def MarkedTowerSourceLevelRequestsAssertions : List MarkedTowerSourceLevelRequest →
    MarkedTowerLevelSourceCache → Prop
  | [],_ => True
  | request::requests,cache => MarkedTowerSourceLevelQueryAssertions request cache ∧
      MarkedTowerSourceLevelRequestsAssertions requests (markedTowerSourceLevelQuery request cache).2

/-- Every output dictionary in ANY mixed R/M/FULL history has exactly its cold
    key/weight population, and EVERY actual assertion succeeds at its own cache. -/
theorem marked_tower_source_level_requests_ENTIRE_dictionary (requests : List MarkedTowerSourceLevelRequest)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) :
    MarkedTowerSourceLevelResponsesPerm (markedTowerSourceLevelRequests requests cache).1
      (requests.map markedTowerSourceLevelColdResponse) ∧
    MarkedTowerLevelSourceCacheModels (markedTowerSourceLevelRequests requests cache).2 ∧
    MarkedTowerSourceLevelRequestsAssertions requests cache := by
  induction requests generalizing cache with
  | nil => exact ⟨True.intro,valid,True.intro⟩
  | cons request requests ih =>
    have head := marked_tower_source_level_query_ENTIRE_dictionary request cache valid
    have tail := ih (markedTowerSourceLevelQuery request cache).2 head.2.1
    exact ⟨⟨head.1,tail.1⟩,tail.2.1,head.2.2,tail.2.2⟩

/-- Repeating the actual wrapper reruns no raw recursion and changes no cache. -/
theorem marked_tower_source_R_cached_ENTIRE_repeat (size mu chi : Nat) (cache : MarkedTowerLevelSourceCache) :
    let first := markedTowerSourceRCached size mu chi cache
    markedTowerSourceRCached size mu chi first.2=(first.1,first.2) := by
  simp only [markedTowerSourceRCached,marked_tower_level_raw_cached_source_ENTIRE_repeat]

theorem marked_tower_source_M_cached_ENTIRE_repeat (size mu chi : Nat) (cache : MarkedTowerLevelSourceCache) :
    let first := markedTowerSourceMCached size mu chi cache
    markedTowerSourceMCached size mu chi first.2=(first.1,first.2) := by
  simp only [markedTowerSourceMCached,marked_tower_level_raw_cached_source_ENTIRE_repeat]

theorem marked_tower_source_M_full_cached_ENTIRE_repeat (size mu chi : Nat) (cache : MarkedTowerLevelSourceCache) :
    let first := markedTowerSourceMFullCached size mu chi cache
    markedTowerSourceMFullCached size mu chi first.2=(first.1,first.2) := by
  simp only [markedTowerSourceMFullCached,marked_tower_source_M_cached_ENTIRE_repeat]

theorem marked_tower_source_R_cached_ENTIRE_raw_getter (size mu chi : Nat)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) (wanted : List Nat) :
    weightedTableLookup (markedTowerSourceRCached size mu chi cache).1 wanted=
      weightedTableLookup (markedTowerSourceRCold (size+1) mu chi) wanted :=
  marked_tower_source_table_ENTIRE_permutation_observation _ _
    (marked_tower_source_R_cached_ENTIRE_dictionary size mu chi cache valid).1 _

theorem marked_tower_source_M_cached_ENTIRE_raw_getter (size mu chi : Nat)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerSourceMCached size mu chi cache).1 wanted=
      weightedTableLookup (markedTowerNativeMTable size mu chi) wanted := by
  exact (marked_tower_source_table_ENTIRE_permutation_observation _ _
    (marked_tower_source_M_cached_ENTIRE_dictionary size mu chi cache valid).1 _).trans
      (marked_tower_source_M_cold_ENTIRE_raw_getter size mu chi wanted)

theorem marked_tower_source_M_full_cached_ENTIRE_raw_getter (size mu chi : Nat)
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerSourceMFullCached size mu chi cache).1 wanted=
      weightedTableLookup (markedTowerSourceMFullCold size mu chi) wanted :=
  marked_tower_source_table_ENTIRE_permutation_observation _ _
    (marked_tower_source_M_full_cached_ENTIRE_dictionary size mu chi cache valid).1 _

section Physical
variable {V : Type u} {h : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children none)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})
include colors indexing in
theorem marked_tower_source_R_cached_ENTIRE_original_getter
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) (wanted : List Nat) :
    weightedTableLookup (markedTowerSourceRCached (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) cache).1 wanted=
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none)
      (fun graph => markedTowerRootDegreeWordRaw (markedTowerActualRootDegreeWord listing indexing graph)=wanted)⟩ : Int) := by
  rw [marked_tower_source_R_cached_ENTIRE_raw_getter _ _ _ cache valid]
  have positive := finite_listing_positive listing h
  have length : listing.elements.length-1+1=listing.elements.length := by omega
  rw [length]
  exact marked_tower_level_cold_R_ENTIRE_original_getter listing colors indexing wanted
end Physical
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

section PhysicalReturn
variable {V : Type u} {h r : V} {marks children : V → Prop}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : V // children v})
include colors indexing in
theorem marked_tower_source_M_cached_ENTIRE_original_getter
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerSourceMCached (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) cache).1 wanted=
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
      (fun graph => markedTowerNativeMKey (levelActualNamedReturnCoordinateInputKey listing indexing true graph)=wanted)⟩ : Int) :=
  (marked_tower_source_table_ENTIRE_permutation_observation _ _
    (marked_tower_source_M_cached_ENTIRE_dictionary _ _ _ cache valid).1 _).trans
      (marked_tower_level_cold_M_ENTIRE_original_getter listing colors indexing wanted)

include colors indexing in
theorem marked_tower_source_M_full_cached_ENTIRE_original_getter
    (cache : MarkedTowerLevelSourceCache) (valid : MarkedTowerLevelSourceCacheModels cache) (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerSourceMFullCached (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) cache).1 wanted=
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
      (fun graph => markedTowerNativeMKey (levelActualNamedChildInputKey listing indexing graph)=wanted)⟩ : Int) :=
  (marked_tower_source_M_full_cached_ENTIRE_raw_getter _ _ _ cache valid wanted).trans
    (marked_tower_level_cold_M_full_ENTIRE_original_getter listing colors indexing wanted)
end PhysicalReturn

/-- Actual level/assembly namespaces and the independent W memo coexist. -/
structure MarkedTowerSourceRootCache where
  levels : MarkedTowerLevelSourceCache
  w : MarkedTowerWCache

def MarkedTowerSourceRootCacheModels (cache : MarkedTowerSourceRootCache) : Prop :=
  MarkedTowerLevelSourceCacheModels cache.levels ∧ MarkedTowerWCacheModels cache.w

/-- Warm R runs before the actual W child traversal. Both updates survive
    the group boundary; early rejection returns the entire unchanged state. -/
noncomputable def markedTowerSourceWarmRootGroup (plain proper sigma sing j : Nat)
    (cache : MarkedTowerSourceRootCache) : Int×MarkedTowerSourceRootCache :=
  if MarkedTowerNativeRootEarlyRejected plain proper sigma sing j then (0,cache) else
  let root := markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels
  let run := markedTowerSourceRootRTraversal (plain+proper+1) (plain+proper-sigma-sing)
    (proper-sigma) (plain-sing) root.1 cache.w
  (((Binomial plain sing*Binomial proper sigma : Nat) : Int)*run.1,⟨root.2,run.2⟩)

/-- The same execution now carries warm lvl/mapped/asm/dptree and shared W
    state through the complete R and child schedule. -/
theorem marked_tower_source_root_ENTIRE_warm_R_group_execution
    (plain proper sigma sing j : Nat) (cache : MarkedTowerSourceRootCache)
    (valid : MarkedTowerSourceRootCacheModels cache) :
    let run := markedTowerSourceWarmRootGroup plain proper sigma sing j cache
    run.1=markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j ∧
      MarkedTowerSourceRootCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  unfold markedTowerSourceWarmRootGroup
  by_cases rejected : MarkedTowerNativeRootEarlyRejected plain proper sigma sing j
  · rw [ite_eq_left rejected]
    exact ⟨(marked_tower_native_root_ENTIRE_key_first_early_rejection plain proper sigma sing j rejected).symm,
      valid,fun _ member => member⟩
  · rw [ite_eq_right rejected]
    have root := marked_tower_source_R_cached_ENTIRE_dictionary (sing+sigma+j) sigma j cache.levels valid.1
    have traversal := marked_tower_source_root_ENTIRE_R_traversal
      (plain+proper+1) (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (by omega)
      (markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels).1 cache.w valid.2
    refine ⟨?_,⟨root.2,traversal.2.1⟩,traversal.2.2⟩
    change ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*_=_
    rw [traversal.1,marked_tower_source_table_ENTIRE_permutation_observation _ _ root.1,
      marked_tower_source_R_cold_ENTIRE_root_production_observation]
    rfl

/-- Values of the complete native group loop depend only on modeled W values,
    while each execution retains its own actual cache history. -/
theorem marked_tower_native_root_ENTIRE_groups_cache_value_invariant (plain proper : Nat)
    (groups : List (Nat×Nat×Nat)) (a b : MarkedTowerWCache)
    (am : MarkedTowerWCacheModels a) (bm : MarkedTowerWCacheModels b) :
    (markedTowerWCachedRootGroups plain proper groups a).1=(markedTowerWCachedRootGroups plain proper groups b).1 := by
  induction groups generalizing a b with
  | nil => rfl
  | cons first rest ih =>
    have ah := marked_tower_native_root_ENTIRE_group_shared_execution plain proper first.1 first.2.2 first.2.1 a am
    have bh := marked_tower_native_root_ENTIRE_group_shared_execution plain proper first.1 first.2.2 first.2.1 b bm
    change (_/(Factorial first.2.1 : Int)).toNat+_=(_/(Factorial first.2.1 : Int)).toNat+_
    rw [ah.1,bh.1,ih _ _ ah.2.1 bh.2.1]

noncomputable def markedTowerSourceWarmRootGroups (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerSourceRootCache → Nat×MarkedTowerSourceRootCache
  | [],cache => (0,cache)
  | group::groups,cache =>
    let run := markedTowerSourceWarmRootGroup plain proper group.1 group.2.2 group.2.1 cache
    let tail := markedTowerSourceWarmRootGroups plain proper groups run.2
    ((run.1/(Factorial group.2.1 : Int)).toNat+tail.1,tail.2)

/-- EVERY warm R/root group shares the level and W states returned by its
    predecessor. Integer division follows the entire signed group sum. -/
theorem marked_tower_source_root_ENTIRE_warm_R_groups_execution (plain proper : Nat)
    (groups : List (Nat×Nat×Nat)) (cache : MarkedTowerSourceRootCache)
    (valid : MarkedTowerSourceRootCacheModels cache) :
    let run := markedTowerSourceWarmRootGroups plain proper groups cache
    run.1=(markedTowerWCachedRootGroups plain proper groups cache.w).1 ∧
      MarkedTowerSourceRootCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  induction groups generalizing cache with
  | nil => exact ⟨rfl,valid,fun _ member => member⟩
  | cons group groups ih =>
    have head := marked_tower_source_root_ENTIRE_warm_R_group_execution
      plain proper group.1 group.2.2 group.2.1 cache valid
    have oldHead := marked_tower_native_root_ENTIRE_group_shared_execution
      plain proper group.1 group.2.2 group.2.1 cache.w valid.2
    let headRun := markedTowerSourceWarmRootGroup plain proper group.1 group.2.2 group.2.1 cache
    let oldRun := markedTowerWCachedRootGroup plain proper group.1 group.2.2 group.2.1 cache.w
    have tail := ih headRun.2 head.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (head.2.2 member)⟩
    change (headRun.1/(Factorial group.2.1 : Int)).toNat+_=
      (oldRun.1/(Factorial group.2.1 : Int)).toNat+_
    rw [head.1,oldHead.1,tail.1,
      marked_tower_native_root_ENTIRE_groups_cache_value_invariant plain proper groups
        headRun.2.w oldRun.2 head.2.1.2 oldHead.2.1]

/-- ENTIRE original physical root graph census with warm actual R execution
    and both cache namespaces carried through EVERY root-group boundary. -/
theorem marked_tower_source_root_ENTIRE_warm_R_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerSourceRootCache) (valid : MarkedTowerSourceRootCacheModels cache) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerSourceWarmRootGroups plain proper (markedTowerNativeRootGroups plain proper) cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerSourceRootCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have run := marked_tower_source_root_ENTIRE_warm_R_groups_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length
    (markedTowerNativeRootGroups
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length) cache valid
  have original := marked_tower_original_root_ENTIRE_graph_census_shared_parent_execution vertices header marks cache.w valid.2
  exact ⟨run.1.trans original.1,run.2⟩
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Histogram insertion retains every visited nonzero-increment key, including
    keys whose signed total later becomes zero. -/
theorem marked_tower_source_histogram_fold_ENTIRE_keys {K : Type}
    (entries table : FiniteWeightedTable K) (key : K) :
    key∈(entries.foldl markedTowerHistogramAddEntry table).map Prod.fst ↔
      key∈table.map Prod.fst ∨ ∃ row∈entries,row.1=key ∧ row.2≠0 := by
  induction entries generalizing table with
  | nil => simp
  | cons row rest ih =>
    rw [List.foldl_cons,ih]
    have add : key∈(markedTowerHistogramAddEntry table row).map Prod.fst ↔
        key∈table.map Prod.fst ∨ row.1=key ∧ row.2≠0 := by
      unfold markedTowerHistogramAddEntry
      by_cases zero : row.2=0
      · rw [ite_eq_left zero]
        simp only [zero,ne_eq,not_true_eq_false,and_false,or_false]
      · rw [ite_eq_right zero,standalone_cfg_dictionary_write_keys,
          marked_tower_source_table_insert_ENTIRE_keys]
        constructor
        · rintro (same | inside)
          · exact Or.inr ⟨same.symm,zero⟩
          · exact Or.inl inside
        · rintro (inside | ⟨same,_⟩)
          · exact Or.inr inside
          · exact Or.inl same.symm
    rw [add]
    simp only [List.mem_cons,exists_eq_or_imp,or_assoc]

theorem marked_tower_source_histogram_accumulate_ENTIRE_permutation {K : Type}
    (first second : FiniteWeightedTable K) (same : first.Perm second) :
    (markedTowerHistogramAccumulate first).Perm (markedTowerHistogramAccumulate second) := by
  apply marked_tower_source_table_ENTIRE_key_lookup_permutation _ _
    (marked_tower_ENTIRE_literal_histogram_accumulation_unique first)
    (marked_tower_ENTIRE_literal_histogram_accumulation_unique second)
  · intro key
    simp only [markedTowerHistogramAccumulate,marked_tower_source_histogram_fold_ENTIRE_keys,
      List.map_nil,List.not_mem_nil,false_or]
    constructor <;> rintro ⟨row,member,conditions⟩
    · exact ⟨row,same.mem_iff.mp member,conditions⟩
    · exact ⟨row,same.mem_iff.mpr member,conditions⟩
  · intro key
    change weightedTableObservation (markedTowerHistogramAccumulate first) _=
      weightedTableObservation (markedTowerHistogramAccumulate second) _
    rw [marked_tower_ENTIRE_literal_histogram_accumulation_observation,
      marked_tower_ENTIRE_literal_histogram_accumulation_observation]
    exact marked_tower_source_table_ENTIRE_permutation_observation first second same _

theorem marked_tower_native_ENTIRE_sparse_M_table_positive (size mu chi : Nat) :
    ∀ row∈markedTowerNativeMTable size mu chi,0<row.2 := by
  intro row inside
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp inside
  have nonzero := (level_native_named_return_coordinate_sparse_entry size mu chi true true original.1 original.2).mp member
  exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero nonzero.2)

theorem marked_tower_source_M_cached_ENTIRE_native_permutation (size mu chi : Nat)
    (cache : MarkedTowerLevelSourceCache) (models : MarkedTowerLevelSourceCacheModels cache) :
    (markedTowerSourceMCached size mu chi cache).1.Perm (markedTowerNativeMTable size mu chi) := by
  apply (marked_tower_source_M_cached_ENTIRE_dictionary size mu chi cache models).1.trans
  exact marked_tower_source_table_ENTIRE_positive_permutation _ _
    (marked_tower_source_M_cold_ENTIRE_unique size mu chi)
    (marked_tower_native_ENTIRE_sparse_M_table_unique size mu chi)
    (marked_tower_source_M_cold_ENTIRE_positive size mu chi)
    (marked_tower_native_ENTIRE_sparse_M_table_positive size mu chi)
    (marked_tower_source_M_cold_ENTIRE_raw_getter size mu chi)

/-- The source W memo stores its actual row order. Its complete rows, rather
    than an artificially normalized table, model the native population. -/
def MarkedTowerSourceWCacheModels (cache : MarkedTowerWCache) : Prop :=
  (cache.map Sigma.fst).Nodup ∧ ∀ entry∈cache,
    entry.2.Perm (markedTowerNativeWProduction entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2)

def MarkedTowerSourceRecursiveCacheModels (cache : MarkedTowerSourceRootCache) : Prop :=
  MarkedTowerLevelSourceCacheModels cache.levels ∧ MarkedTowerSourceWCacheModels cache.w

abbrev MarkedTowerSourceWCachedQuery := (size marks : Nat) → Bool → (depth : Nat) →
  MarkedTowerSourceRootCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceRootCache

def MarkedTowerSourceTableRunModels {K : Type}
    (run : MarkedTowerSourceRootCache → FiniteWeightedTable K×MarkedTowerSourceRootCache)
    (value : FiniteWeightedTable K) : Prop :=
  ∀ cache,MarkedTowerSourceRecursiveCacheModels cache →
    (run cache).1.Perm value ∧ MarkedTowerSourceRecursiveCacheModels (run cache).2 ∧ cache.w ⊆ (run cache).2.w

def markedTowerSourceStatePure {A : Type} (value : A) (cache : MarkedTowerSourceRootCache) :
    A×MarkedTowerSourceRootCache := (value,cache)

def markedTowerSourceStateBind {A B : Type}
    (run : MarkedTowerSourceRootCache → A×MarkedTowerSourceRootCache)
    (next : A → MarkedTowerSourceRootCache → B×MarkedTowerSourceRootCache)
    (cache : MarkedTowerSourceRootCache) : B×MarkedTowerSourceRootCache :=
  let first := run cache
  next first.1 first.2

def markedTowerSourceStateFlatMap {I A : Type}
    (branch : I → MarkedTowerSourceRootCache → List A×MarkedTowerSourceRootCache) :
    List I → MarkedTowerSourceRootCache → List A×MarkedTowerSourceRootCache
  | [],cache => ([],cache)
  | first::rest,cache =>
    let head := branch first cache
    let tail := markedTowerSourceStateFlatMap branch rest head.2
    (head.1++tail.1,tail.2)

theorem marked_tower_source_state_ENTIRE_pure {K : Type} (value : FiniteWeightedTable K) :
    MarkedTowerSourceTableRunModels (markedTowerSourceStatePure value) value :=
  fun _ models => ⟨List.Perm.refl _,models,fun _ member => member⟩

theorem marked_tower_source_state_ENTIRE_flatMap {I K : Type}
    (branch : I → MarkedTowerSourceRootCache → FiniteWeightedTable K×MarkedTowerSourceRootCache)
    (rows : List I) (reference : I → FiniteWeightedTable K)
    (correct : ∀ row∈rows,MarkedTowerSourceTableRunModels (branch row) (reference row)) :
    MarkedTowerSourceTableRunModels (markedTowerSourceStateFlatMap branch rows) (rows.flatMap reference) := by
  induction rows with
  | nil => exact marked_tower_source_state_ENTIRE_pure []
  | cons row rest ih =>
    intro cache models
    have head := correct row List.mem_cons_self cache models
    have tail := ih (fun next member => correct next (List.mem_cons_of_mem _ member)) _ head.2.1
    exact ⟨head.1.append tail.1,tail.2.1,fun entry member => tail.2.2 (head.2.2 member)⟩

theorem marked_tower_source_state_ENTIRE_transform {K L : Type}
    (run : MarkedTowerSourceRootCache → FiniteWeightedTable K×MarkedTowerSourceRootCache)
    (reference : FiniteWeightedTable K) (correct : MarkedTowerSourceTableRunModels run reference)
    (transform : FiniteWeightedTable K → FiniteWeightedTable L)
    (respects : ∀ first second,first.Perm second → (transform first).Perm (transform second)) :
    MarkedTowerSourceTableRunModels
      (markedTowerSourceStateBind run (fun rows => markedTowerSourceStatePure (transform rows)))
      (transform reference) := by
  intro cache models
  have before := correct cache models
  exact ⟨respects _ _ before.1,before.2⟩

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- A stateful query can change row order; its complete rows are traversed in
    that actual order, with each branch retaining the preceding state. -/
theorem marked_tower_source_state_ENTIRE_query_flatMap {K L T : Type}
    (run : MarkedTowerSourceRootCache → FiniteWeightedTable K×MarkedTowerSourceRootCache)
    (expected : FiniteWeightedTable K) (correct : MarkedTowerSourceTableRunModels run expected)
    (select : FiniteWeightedTable K → List T)
    (respects : ∀ first second,first.Perm second → (select first).Perm (select second))
    (branch : T → MarkedTowerSourceRootCache → FiniteWeightedTable L×MarkedTowerSourceRootCache)
    (reference : T → FiniteWeightedTable L)
    (branches : ∀ row,MarkedTowerSourceTableRunModels (branch row) (reference row)) :
    MarkedTowerSourceTableRunModels
      (markedTowerSourceStateBind run (fun rows => markedTowerSourceStateFlatMap branch (select rows)))
      ((select expected).flatMap reference) := by
  intro cache models
  have first := correct cache models
  have next := marked_tower_source_state_ENTIRE_flatMap branch (select (run cache).1) reference
    (fun row _ => branches row) _ first.2.1
  exact ⟨next.1.trans ((respects _ _ first.1).flatMap_right reference),next.2.1,
    fun entry member => next.2.2 (first.2.2 member)⟩

theorem marked_tower_source_child_options_ENTIRE_permutation
    (row : MarkedTowerNumericChildRow) (free proper depth : Nat) (input : Nat×Bool)
    (first second : FiniteWeightedTable (Fin (depth+1) → Nat)) (same : first.Perm second) :
    (markedTowerNativeChildOptionsFromTable row free proper depth input first).Perm
      (markedTowerNativeChildOptionsFromTable row free proper depth input second) := by
  unfold markedTowerNativeChildOptionsFromTable
  dsimp only
  by_cases zero : Binomial free (row.1-row.2.1)*Binomial proper row.2.1*(if row.2.2 then row.2.1 else 1)=0
  · rw [ite_eq_left zero,ite_eq_left zero]
  · rw [ite_eq_right zero,ite_eq_right zero]
    exact same.flatMap_right _

def MarkedTowerSourceWQueryModels (parent : Nat) (query : MarkedTowerSourceWCachedQuery) : Prop :=
  ∀ child,child<parent → ∀ marks em depth,
    MarkedTowerSourceTableRunModels (query child marks em depth) (markedTowerNativeWProduction child marks em depth)

/-- EVERY actual child call precedes both child-label and empty-table pruning.
    Warm M/assembly state and W memo are carried through all child branches. -/
noncomputable def markedTowerSourceWChildrenRec (query : MarkedTowerSourceWCachedQuery) (depth : Nat) :
    List (Nat×Bool) → Nat → Nat → Nat → (Fin depth → Nat) → Int → MarkedTowerSourceRootCache →
      FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceRootCache
  | [],size,proper,_,acc,weight,cache => (if size=0 ∧ proper=0 then [(acc,weight)] else [],cache)
  | input::inputs,size,proper,free,acc,weight,cache =>
    markedTowerSourceStateFlatMap (fun childSize =>
      markedTowerSourceStateFlatMap (fun childMarks =>
        markedTowerSourceStateFlatMap (fun childEntry =>
          markedTowerSourceStateBind (query childSize childMarks childEntry (depth+1)) (fun sub =>
            markedTowerSourceStateFlatMap (fun entry =>
              markedTowerSourceWChildrenRec query depth inputs (size-childSize) (proper-childMarks)
                (free-(childSize-childMarks)) (fun j => acc j+entry.1 j) (weight*entry.2))
              (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input sub)))
          boolListing.elements)
        (List.range' 1 (min proper childSize)))
      (List.range' 2 (size-1)) cache

theorem marked_tower_source_W_children_ENTIRE_execution
    (query : MarkedTowerSourceWCachedQuery) (parent depth : Nat)
    (callback : MarkedTowerSourceWQueryModels parent query) (inputs : List (Nat×Bool))
    (remaining proper free : Nat) (small : remaining<parent) (acc : Fin depth → Nat) (weight : Int) :
    MarkedTowerSourceTableRunModels
      (markedTowerSourceWChildrenRec query depth inputs remaining proper free acc weight)
      (markedTowerNativeChildrenRecWith markedTowerNativeWProduction depth inputs remaining proper free acc weight) := by
  induction inputs generalizing remaining proper free acc weight with
  | nil => exact marked_tower_source_state_ENTIRE_pure _
  | cons input inputs ih =>
    simp only [markedTowerSourceWChildrenRec,markedTowerNativeChildrenRecWith]
    apply marked_tower_source_state_ENTIRE_flatMap
    intro childSize member
    have smaller := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent remaining childSize small member
    apply marked_tower_source_state_ENTIRE_flatMap
    intro childMarks _
    apply marked_tower_source_state_ENTIRE_flatMap
    intro childEntry _
    apply marked_tower_source_state_ENTIRE_query_flatMap
      (query childSize childMarks childEntry (depth+1))
      (markedTowerNativeWProduction childSize childMarks childEntry (depth+1))
      (callback childSize smaller childMarks childEntry (depth+1))
      (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input)
      (marked_tower_source_child_options_ENTIRE_permutation _ _ _ _ _)
    intro entry
    exact ih _ _ _ (by omega) _ _

noncomputable def markedTowerSourceWChildrenDictionary (query : MarkedTowerSourceWCachedQuery) (depth : Nat)
    (inputs : List (Nat×Bool)) (remaining proper free : Nat) :
    MarkedTowerSourceRootCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceRootCache :=
  markedTowerSourceStateBind
    (markedTowerSourceWChildrenRec query depth inputs remaining proper free (fun _ => 0) 1)
    (fun entries => markedTowerSourceStatePure (markedTowerHistogramAccumulate entries))

theorem marked_tower_source_W_children_dictionary_ENTIRE_execution
    (query : MarkedTowerSourceWCachedQuery) (parent depth : Nat)
    (callback : MarkedTowerSourceWQueryModels parent query) (inputs : List (Nat×Bool))
    (remaining proper free : Nat) (small : remaining<parent) :
    MarkedTowerSourceTableRunModels
      (markedTowerSourceWChildrenDictionary query depth inputs remaining proper free)
      (markedTowerNativeChildrenDictionaryWith markedTowerNativeWProduction depth inputs remaining proper free) :=
  marked_tower_source_state_ENTIRE_transform _ _
    (marked_tower_source_W_children_ENTIRE_execution query parent depth callback inputs remaining proper free small _ _)
    _ marked_tower_source_histogram_accumulate_ENTIRE_permutation

theorem marked_tower_source_rows_ENTIRE_flatMap_permutation {A B : Type}
    (rows : List A) (first second : A → List B) (same : ∀ row∈rows,(first row).Perm (second row)) :
    (rows.flatMap first).Perm (rows.flatMap second) := by
  induction rows with
  | nil => exact List.Perm.refl _
  | cons row rest ih =>
    exact (same row List.mem_cons_self).append
      (ih (fun next member => same next (List.mem_cons_of_mem _ member)))

theorem marked_tower_source_W_item_from_children_ENTIRE_permutation
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat) (entry : MarkedTowerNativeMKey×Int)
    (first second : FiniteWeightedTable (Fin depth → Nat)) (same : first.Perm second) :
    (markedTowerNativeWMItemFromChildren size marks em sigma sing depth entry first).Perm
      (markedTowerNativeWMItemFromChildren size marks em sigma sing depth entry second) := by
  have empty : (first=[] ↔ second=[]) := by
    constructor
    · intro eq
      exact List.length_eq_zero_iff.mp (same.length_eq.symm.trans (congrArg List.length eq))
    · intro eq
      exact List.length_eq_zero_iff.mp (same.length_eq.trans (congrArg List.length eq))
  unfold markedTowerNativeWMItemFromChildren
  by_cases zero : first=[]
  · rw [ite_eq_left zero,ite_eq_left (empty.mp zero)]
  · rw [ite_eq_right zero,ite_eq_right (fun h => zero (empty.mpr h))]
    apply marked_tower_source_rows_ENTIRE_flatMap_permutation
    intro hist _
    dsimp only
    split
    · exact List.Perm.refl _
    · exact (same.map _).map _

noncomputable def markedTowerSourceWMItem (query : MarkedTowerSourceWCachedQuery)
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat) (entry : MarkedTowerNativeMKey×Int) :
    MarkedTowerSourceRootCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceRootCache :=
  markedTowerSourceStateBind (markedTowerSourceWChildrenDictionary query depth entry.1.2
    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))
    (fun combs => markedTowerSourceStatePure (markedTowerNativeWMItemFromChildren size marks em sigma sing depth entry combs))

theorem marked_tower_source_W_item_ENTIRE_execution (query : MarkedTowerSourceWCachedQuery)
    (size marks : Nat) (em : Bool) (positive : 0<size) (callback : MarkedTowerSourceWQueryModels size query)
    (sigma sing depth : Nat) (entry : MarkedTowerNativeMKey×Int) :
    MarkedTowerSourceTableRunModels (markedTowerSourceWMItem query size marks em sigma sing depth entry)
      (markedTowerNativeWMItemEntriesWith markedTowerNativeWProduction size marks em sigma sing depth entry) :=
  marked_tower_source_state_ENTIRE_transform _ _
    (marked_tower_source_W_children_dictionary_ENTIRE_execution query size depth callback entry.1.2 _ _ _ (by omega))
    _ (marked_tower_source_W_item_from_children_ENTIRE_permutation size marks em sigma sing depth entry)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

noncomputable def markedTowerSourceRecursiveMQuery (size mu chi : Nat)
    (cache : MarkedTowerSourceRootCache) : FiniteWeightedTable MarkedTowerNativeMKey×MarkedTowerSourceRootCache :=
  let run := markedTowerSourceMCached size mu chi cache.levels
  (run.1,⟨run.2,cache.w⟩)

theorem marked_tower_source_recursive_M_ENTIRE_execution (size mu chi : Nat) :
    MarkedTowerSourceTableRunModels (markedTowerSourceRecursiveMQuery size mu chi)
      (markedTowerNativeMTable size mu chi) := by
  intro cache models
  have run := marked_tower_source_M_cached_ENTIRE_dictionary size mu chi cache.levels models.1
  exact ⟨marked_tower_source_M_cached_ENTIRE_native_permutation size mu chi cache.levels models.1,
    ⟨run.2,models.2⟩,fun _ member => member⟩

/-- M executes even when the following parent-label test rejects the group;
    its actual lvl/mapped/asm/dptree updates survive that rejection. -/
noncomputable def markedTowerSourceWTmp (query : MarkedTowerSourceWCachedQuery)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerSourceRootCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceRootCache :=
  if MarkedTowerNativeWGroupRejected size marks em sigma sing j then markedTowerSourceStatePure [] else
    markedTowerSourceStateBind (markedTowerSourceRecursiveMQuery (sing+sigma+j+1) sigma j) (fun table =>
      if markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then markedTowerSourceStatePure [] else
        markedTowerSourceStateBind
          (markedTowerSourceStateFlatMap (markedTowerSourceWMItem query size marks em sigma sing depth) table)
          (fun entries => markedTowerSourceStatePure (markedTowerHistogramAccumulate entries)))

theorem marked_tower_source_W_tmp_ENTIRE_execution (query : MarkedTowerSourceWCachedQuery)
    (size marks : Nat) (em : Bool) (positive : 0<size) (callback : MarkedTowerSourceWQueryModels size query)
    (sigma sing j depth : Nat) :
    MarkedTowerSourceTableRunModels (markedTowerSourceWTmp query size marks em sigma sing j depth)
      (markedTowerNativeWMProductionTmpWith markedTowerNativeWProduction size marks em sigma sing j depth) := by
  unfold markedTowerSourceWTmp markedTowerNativeWMProductionTmpWith
  by_cases rejected : MarkedTowerNativeWGroupRejected size marks em sigma sing j
  · rw [ite_eq_left rejected,ite_eq_left (Or.inl rejected)]
    exact marked_tower_source_state_ENTIRE_pure _
  · rw [ite_eq_right rejected]
    by_cases zero : markedTowerNumericWParentLabelFactor size marks em sigma sing=0
    · rw [ite_eq_left (Or.inr zero)]
      simp only [ite_eq_left zero]
      intro cache models
      have run := marked_tower_source_recursive_M_ENTIRE_execution (sing+sigma+j+1) sigma j cache models
      exact ⟨List.Perm.refl _,run.2⟩
    · rw [ite_eq_right (fun h => h.elim rejected zero)]
      simp only [ite_eq_right zero]
      apply marked_tower_source_state_ENTIRE_transform _ _ _ markedTowerHistogramAccumulate
        marked_tower_source_histogram_accumulate_ENTIRE_permutation
      apply marked_tower_source_state_ENTIRE_query_flatMap
        (markedTowerSourceRecursiveMQuery (sing+sigma+j+1) sigma j)
        (markedTowerNativeMTable (sing+sigma+j+1) sigma j)
        (marked_tower_source_recursive_M_ENTIRE_execution _ _ _)
        id (fun _ _ same => same)
      intro entry
      exact marked_tower_source_W_item_ENTIRE_execution query size marks em positive callback sigma sing depth entry

noncomputable def markedTowerSourceWDividedGroup (query : MarkedTowerSourceWCachedQuery)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerSourceRootCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceRootCache :=
  markedTowerSourceStateBind (markedTowerSourceWTmp query size marks em sigma sing j depth)
    (fun entries => markedTowerSourceStatePure (entries.map (fun entry => (entry.1,entry.2/(Factorial j : Int)))))

theorem marked_tower_source_W_group_ENTIRE_execution (query : MarkedTowerSourceWCachedQuery)
    (size marks : Nat) (em : Bool) (positive : 0<size) (callback : MarkedTowerSourceWQueryModels size query)
    (sigma sing j depth : Nat) :
    MarkedTowerSourceTableRunModels (markedTowerSourceWDividedGroup query size marks em sigma sing j depth)
      (markedTowerNativeWMProductionDividedGroupWith markedTowerNativeWProduction size marks em sigma sing j depth) :=
  marked_tower_source_state_ENTIRE_transform _ _
    (marked_tower_source_W_tmp_ENTIRE_execution query size marks em positive callback sigma sing j depth)
    _ (fun _ _ same => same.map _)

noncomputable def markedTowerSourceWOut (query : MarkedTowerSourceWCachedQuery)
    (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerSourceRootCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceRootCache :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    markedTowerSourceStateBind (markedTowerSourceStateFlatMap (fun sigma =>
      markedTowerSourceStateFlatMap (fun j =>
        markedTowerSourceStateFlatMap (fun sing => markedTowerSourceWDividedGroup query size marks em sigma sing j depth)
          (List.range size))
        (List.range (marks-bitValue em+1)))
      (List.range (marks-bitValue em+1)))
      (fun entries => markedTowerSourceStatePure (markedTowerHistogramAccumulate entries))
  else markedTowerSourceStatePure []

theorem marked_tower_source_W_out_ENTIRE_execution (query : MarkedTowerSourceWCachedQuery)
    (size marks : Nat) (em : Bool) (depth : Nat) (callback : MarkedTowerSourceWQueryModels size query) :
    MarkedTowerSourceTableRunModels (markedTowerSourceWOut query size marks em depth)
      (markedTowerNativeWMProductionOutWith markedTowerNativeWProduction size marks em depth) := by
  unfold markedTowerSourceWOut markedTowerNativeWMProductionOutWith
  by_cases valid : bitValue em≤marks ∧ marks+bitValue (!em)≤size
  · have positive : 0<size := by
      cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at valid <;> omega
    rw [ite_eq_left valid,ite_eq_left valid]
    apply marked_tower_source_state_ENTIRE_transform _ _ _ markedTowerHistogramAccumulate
      marked_tower_source_histogram_accumulate_ENTIRE_permutation
    apply marked_tower_source_state_ENTIRE_flatMap
    intro sigma _
    apply marked_tower_source_state_ENTIRE_flatMap
    intro j _
    apply marked_tower_source_state_ENTIRE_flatMap
    intro sing _
    exact marked_tower_source_W_group_ENTIRE_execution query size marks em positive callback sigma sing j depth
  · rw [ite_eq_right valid,ite_eq_right valid]
    exact marked_tower_source_state_ENTIRE_pure _

/-- The source schedule retains the actual M query on every nonrejected group,
    including zero parent label factors. No W child call occurs in this branch. -/
theorem marked_tower_source_W_tmp_ENTIRE_zero_label_schedule (query : MarkedTowerSourceWCachedQuery)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) (cache : MarkedTowerSourceRootCache)
    (accepted : ¬MarkedTowerNativeWGroupRejected size marks em sigma sing j)
    (zero : markedTowerNumericWParentLabelFactor size marks em sigma sing=0) :
    markedTowerSourceWTmp query size marks em sigma sing j depth cache=
      ([],⟨(markedTowerSourceMCached (sing+sigma+j+1) sigma j cache.levels).2,cache.w⟩) := by
  simp only [markedTowerSourceWTmp,ite_eq_right accepted,markedTowerSourceStateBind,
    markedTowerSourceRecursiveMQuery,ite_eq_left zero,markedTowerSourceStatePure]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Existing exact native memo states embed into the literal source-row model. -/
theorem marked_tower_source_W_cache_ENTIRE_of_native (cache : MarkedTowerWCache)
    (models : MarkedTowerWCacheModels cache) : MarkedTowerSourceWCacheModels cache :=
  ⟨models.1,fun entry member => by rw [models.2 entry member]⟩

theorem marked_tower_source_W_cache_ENTIRE_empty : MarkedTowerSourceWCacheModels [] :=
  ⟨List.nodup_nil,fun _ member => by cases member⟩

theorem marked_tower_source_W_cache_ENTIRE_find (key : MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (models : MarkedTowerSourceWCacheModels cache)
    (table : FiniteWeightedTable (Fin key.2.2.2 → Nat)) (found : markedTowerWCacheFind key cache=some table) :
    table.Perm (markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2) := by
  induction cache with
  | nil => cases found
  | cons entry rest ih =>
    rw [markedTowerWCacheFind] at found
    split at found
    · rename_i same
      cases same
      have sameTable := Option.some.inj found
      rw [←sameTable]
      exact models.2 entry List.mem_cons_self
    · exact ih ⟨(List.nodup_cons.mp models.1).2,fun e member => models.2 e (List.mem_cons_of_mem _ member)⟩ found

theorem marked_tower_source_W_cache_ENTIRE_store (key : MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (models : MarkedTowerSourceWCacheModels cache) (table : FiniteWeightedTable (Fin key.2.2.2 → Nat))
    (correct : table.Perm (markedTowerNativeWProduction key.1 key.2.1 key.2.2.1 key.2.2.2)) :
    MarkedTowerSourceWCacheModels (markedTowerWCacheStore key table cache) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry,filtered,same⟩ := List.mem_map.mp member
      exact (of_decide_eq_true (List.mem_filter.mp filtered).2) same
    · exact models.1.sublist (List.filter_sublist.map Sigma.fst)
  · intro entry member
    rcases List.mem_cons.mp member with same | old
    · subst entry; exact correct
    · exact models.2 entry (List.mem_filter.mp old).1

theorem marked_tower_source_W_cache_ENTIRE_absent_keys (key : MarkedTowerWCacheKey) (cache : MarkedTowerWCache)
    (absent : markedTowerWCacheFind key cache=none) : ∀ entry∈cache,entry.1≠key := by
  induction cache with
  | nil => intro entry member; cases member
  | cons first rest ih =>
    rw [markedTowerWCacheFind] at absent
    split at absent
    · cases absent
    · rename_i different
      intro entry member
      rcases List.mem_cons.mp member with same | old
      · subst entry; exact different
      · exact ih absent entry old

theorem marked_tower_source_W_cache_ENTIRE_original_retained
    (key : MarkedTowerWCacheKey) (table : FiniteWeightedTable (Fin key.2.2.2 → Nat))
    (before after : MarkedTowerWCache) (absent : markedTowerWCacheFind key before=none)
    (kept : before ⊆ after) : before ⊆ markedTowerWCacheStore key table after := by
  intro entry member
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨kept member,
    decide_eq_true (marked_tower_source_W_cache_ENTIRE_absent_keys key before absent entry member)⟩)

/-- Actual source W: literal memo hits are unchanged; misses execute every warm
    M and recursive W child call before storing this actual parent table. -/
noncomputable def markedTowerSourceWFuel : Nat → MarkedTowerSourceWCachedQuery
  | 0,size,marks,em,depth,cache => ((markedTowerWCacheFind (size,marks,em,depth) cache.w).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerWCacheFind (size,marks,em,depth) cache.w with
    | some table => (table,cache)
    | none =>
      let fresh := markedTowerSourceWOut (markedTowerSourceWFuel fuel) size marks em depth cache
      (fresh.1,⟨fresh.2.levels,markedTowerWCacheStore (size,marks,em,depth) fresh.1 fresh.2.w⟩)

theorem marked_tower_source_W_fuel_ENTIRE_execution (fuel size marks : Nat) (em : Bool) (depth : Nat)
    (enough : size<fuel) :
    MarkedTowerSourceTableRunModels (markedTowerSourceWFuel fuel size marks em depth)
      (markedTowerNativeWProduction size marks em depth) := by
  induction fuel generalizing size marks em depth with
  | zero => omega
  | succ fuel ih =>
    intro cache models
    cases found : markedTowerWCacheFind (size,marks,em,depth) cache.w with
    | some table =>
      simp only [markedTowerSourceWFuel,found]
      exact ⟨marked_tower_source_W_cache_ENTIRE_find _ cache.w models.2 table found,models,fun _ member => member⟩
    | none =>
      have callback : MarkedTowerSourceWQueryModels size (markedTowerSourceWFuel fuel) := by
        intro child smaller childMarks childEntry childDepth
        exact ih child childMarks childEntry childDepth (by omega)
      have fresh := marked_tower_source_W_out_ENTIRE_execution (markedTowerSourceWFuel fuel) size marks em depth callback cache models
      have correct : (markedTowerSourceWOut (markedTowerSourceWFuel fuel) size marks em depth cache).1.Perm
          (markedTowerNativeWProduction size marks em depth) := by
        rw [marked_tower_native_ENTIRE_recursive_production_table_equation]
        exact fresh.1
      simp only [markedTowerSourceWFuel,found]
      exact ⟨correct,⟨fresh.2.1.1,marked_tower_source_W_cache_ENTIRE_store _ _ fresh.2.1.2 _ correct⟩,
        marked_tower_source_W_cache_ENTIRE_original_retained _ _ cache.w _ found fresh.2.2⟩

noncomputable def markedTowerSourceW (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerSourceRootCache → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceRootCache :=
  markedTowerSourceWFuel (size+1) size marks em depth

/-- At EVERY physical size/depth, the genuine warm-M recursive execution has
    the complete native key/weight population and retains both actual caches. -/
theorem marked_tower_source_W_ENTIRE_execution (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    (markedTowerSourceW size marks em depth cache).1.Perm (markedTowerNativeWProduction size marks em depth) ∧
      MarkedTowerSourceRecursiveCacheModels (markedTowerSourceW size marks em depth cache).2 ∧
      cache.w ⊆ (markedTowerSourceW size marks em depth cache).2.w :=
  marked_tower_source_W_fuel_ENTIRE_execution (size+1) size marks em depth (by omega) cache models

theorem marked_tower_source_W_ENTIRE_hit (fuel size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerSourceRootCache) (table : FiniteWeightedTable (Fin depth → Nat))
    (found : markedTowerWCacheFind (size,marks,em,depth) cache.w=some table) :
    markedTowerSourceWFuel fuel size marks em depth cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerSourceWFuel,found,Option.getD_some]

theorem marked_tower_source_W_ENTIRE_miss (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerSourceRootCache) (absent : markedTowerWCacheFind (size,marks,em,depth) cache.w=none) :
    markedTowerSourceW size marks em depth cache=
      let fresh := markedTowerSourceWOut (markedTowerSourceWFuel size) size marks em depth cache
      (fresh.1,⟨fresh.2.levels,markedTowerWCacheStore (size,marks,em,depth) fresh.1 fresh.2.w⟩) := by
  simp only [markedTowerSourceW,markedTowerSourceWFuel,absent]

theorem marked_tower_source_W_ENTIRE_parent_present (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerSourceRootCache) :
    markedTowerWCacheFind (size,marks,em,depth) (markedTowerSourceW size marks em depth cache).2.w=
      some (markedTowerSourceW size marks em depth cache).1 := by
  cases found : markedTowerWCacheFind (size,marks,em,depth) cache.w with
  | some table => simp only [markedTowerSourceW,markedTowerSourceWFuel,found]
  | none => simp only [markedTowerSourceW,markedTowerSourceWFuel,found,markedTowerWCacheStore,markedTowerWCacheFind,dite_true]

theorem marked_tower_source_W_ENTIRE_repeat (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerSourceRootCache) :
    let run := markedTowerSourceW size marks em depth cache
    markedTowerSourceW size marks em depth run.2=run := by
  exact marked_tower_source_W_ENTIRE_hit (size+1) size marks em depth _ _
    (marked_tower_source_W_ENTIRE_parent_present size marks em depth cache)

theorem marked_tower_source_W_ENTIRE_raw_getter (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) (hist : Fin depth → Nat) :
    standaloneCfgDictionaryRead (markedTowerSourceW size marks em depth cache).1 hist=
      standaloneCfgDictionaryRead (markedTowerNativeWProduction size marks em depth) hist := by
  have same := (marked_tower_source_W_ENTIRE_execution size marks em depth cache models).1
  have nativeUnique : ((markedTowerNativeWProduction size marks em depth).map Prod.fst).Nodup :=
    marked_tower_native_ENTIRE_recursive_production_unique size size marks em depth
  have actualUnique := (same.map Prod.fst).nodup_iff.mpr nativeUnique
  rw [standalone_cfg_dictionary_read_whole_lookup _ actualUnique,
    standalone_cfg_dictionary_read_whole_lookup _ nativeUnique]
  exact marked_tower_source_table_ENTIRE_permutation_observation _ _ same _

/-- EVERY original mixed-entry graph fiber is counted by the actual all-depth
    recursive warm-M source execution, with both cache states retained. -/
theorem marked_tower_source_W_ENTIRE_original_graph_census
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) (cache : MarkedTowerSourceRootCache)
    (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceW vertices.elements.length
      (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) cache
    (finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩ : Int)=
      standaloneCfgDictionaryRead run.1 hist ∧
    MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have execution := marked_tower_source_W_ENTIRE_execution vertices.elements.length
    (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) cache models
  have original := marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_recursive_production_W
    vertices entry marks depth hist
  exact ⟨original.2.2.2.2.trans (marked_tower_source_W_ENTIRE_raw_getter _ _ _ _ cache models hist).symm,execution.2⟩

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

theorem marked_tower_source_dictionary_ENTIRE_permutation_read {K : Type}
    (first second : FiniteWeightedTable K) (same : first.Perm second)
    (unique : (second.map Prod.fst).Nodup) (key : K) :
    standaloneCfgDictionaryRead first key=standaloneCfgDictionaryRead second key := by
  rw [standalone_cfg_dictionary_read_whole_lookup _ ((same.map Prod.fst).nodup_iff.mpr unique),
    standalone_cfg_dictionary_read_whole_lookup _ unique]
  exact marked_tower_source_table_ENTIRE_permutation_observation _ _ same _

/-- Root children use the same actual recursively warm-M W query as every
    internal node, retaining both namespaces through every ordered child call. -/
theorem marked_tower_source_root_children_ENTIRE_execution (parent remaining proper free : Nat)
    (small : remaining<parent) (degrees : List Nat) (cache : MarkedTowerSourceRootCache)
    (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceWChildrenDictionary markedTowerSourceW 0
      (degrees.map (fun t => (t,false))) remaining proper free cache
    standaloneCfgDictionaryRead run.1 (fun i => Fin.elim0 i)=standaloneCfgDictionaryRead
      (markedTowerNativeChildrenDictionary 0 (degrees.map (fun t => (t,false))) remaining proper free)
      (fun i => Fin.elim0 i) ∧ MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have run := marked_tower_source_W_children_dictionary_ENTIRE_execution markedTowerSourceW parent 0
    (fun child _ marks em depth => marked_tower_source_W_fuel_ENTIRE_execution (child+1) child marks em depth (by omega))
    (degrees.map (fun t => (t,false))) remaining proper free small cache models
  refine ⟨?_,run.2⟩
  exact (marked_tower_source_dictionary_ENTIRE_permutation_read _ _ run.1
    (marked_tower_ENTIRE_literal_histogram_accumulation_unique _) _).trans
      (marked_tower_native_root_ENTIRE_children_recursive_production_read parent remaining proper free small degrees)

noncomputable def markedTowerSourceRecursiveRootRTraversal (parent remaining proper free : Nat) :
    FiniteWeightedTable (List Nat) → MarkedTowerSourceRootCache → Int×MarkedTowerSourceRootCache
  | [],cache => (0,cache)
  | entry::entries,cache =>
    let children := markedTowerSourceWChildrenDictionary markedTowerSourceW 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache
    let tail := markedTowerSourceRecursiveRootRTraversal parent remaining proper free entries children.2
    (entry.2*standaloneCfgDictionaryRead children.1 (fun i => Fin.elim0 i)+tail.1,tail.2)

theorem marked_tower_source_root_ENTIRE_recursive_R_traversal (parent remaining proper free : Nat)
    (small : remaining<parent) (entries : FiniteWeightedTable (List Nat))
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceRecursiveRootRTraversal parent remaining proper free entries cache
    run.1=weightedTableObservation entries (fun degrees => standaloneCfgDictionaryRead
      (markedTowerNativeChildrenDictionary 0 (degrees.map (fun t => (t,false))) remaining proper free)
      (fun i => Fin.elim0 i)) ∧ MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  induction entries generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons entry entries ih =>
    have children := marked_tower_source_root_children_ENTIRE_execution parent remaining proper free small entry.1 cache models
    let childRun := markedTowerSourceWChildrenDictionary markedTowerSourceW 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache
    have tail := ih childRun.2 children.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (children.2.2 member)⟩
    change entry.2*standaloneCfgDictionaryRead childRun.1 (fun i => Fin.elim0 i)+_=_
    rw [tail.1,children.1]
    rfl

/-- Complete source root group: warm R, then actual recursively warm-M W,
    with both actual cache namespaces surviving every boundary. -/
noncomputable def markedTowerSourceRecursiveRootGroup (plain proper sigma sing j : Nat)
    (cache : MarkedTowerSourceRootCache) : Int×MarkedTowerSourceRootCache :=
  if MarkedTowerNativeRootEarlyRejected plain proper sigma sing j then (0,cache) else
  let root := markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels
  let run := markedTowerSourceRecursiveRootRTraversal (plain+proper+1) (plain+proper-sigma-sing)
    (proper-sigma) (plain-sing) root.1 ⟨root.2,cache.w⟩
  (((Binomial plain sing*Binomial proper sigma : Nat) : Int)*run.1,run.2)

theorem marked_tower_source_root_ENTIRE_recursive_group_execution (plain proper sigma sing j : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceRecursiveRootGroup plain proper sigma sing j cache
    run.1=markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  unfold markedTowerSourceRecursiveRootGroup
  by_cases rejected : MarkedTowerNativeRootEarlyRejected plain proper sigma sing j
  · rw [ite_eq_left rejected]
    exact ⟨(marked_tower_native_root_ENTIRE_key_first_early_rejection plain proper sigma sing j rejected).symm,
      models,fun _ member => member⟩
  · rw [ite_eq_right rejected]
    have root := marked_tower_source_R_cached_ENTIRE_dictionary (sing+sigma+j) sigma j cache.levels models.1
    have traversal := marked_tower_source_root_ENTIRE_recursive_R_traversal
      (plain+proper+1) (plain+proper-sigma-sing) (proper-sigma) (plain-sing) (by omega)
      (markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels).1
      ⟨(markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels).2,cache.w⟩ ⟨root.2,models.2⟩
    refine ⟨?_,traversal.2⟩
    change ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*_=_
    rw [traversal.1,marked_tower_source_table_ENTIRE_permutation_observation _ _ root.1,
      marked_tower_source_R_cold_ENTIRE_root_production_observation]
    rfl

noncomputable def markedTowerSourceRecursiveRootGroups (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerSourceRootCache → Nat×MarkedTowerSourceRootCache
  | [],cache => (0,cache)
  | group::groups,cache =>
    let run := markedTowerSourceRecursiveRootGroup plain proper group.1 group.2.2 group.2.1 cache
    let tail := markedTowerSourceRecursiveRootGroups plain proper groups run.2
    ((run.1/(Factorial group.2.1 : Int)).toNat+tail.1,tail.2)

theorem marked_tower_source_root_ENTIRE_recursive_groups_execution (plain proper : Nat)
    (groups : List (Nat×Nat×Nat)) (cache : MarkedTowerSourceRootCache)
    (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceRecursiveRootGroups plain proper groups cache
    run.1=(groups.map (fun group => (markedTowerNativeRootKeyFirstAccumulator plain proper
      group.1 group.2.2 group.2.1/(Factorial group.2.1 : Int)).toNat)).sum ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  induction groups generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons group groups ih =>
    have head := marked_tower_source_root_ENTIRE_recursive_group_execution
      plain proper group.1 group.2.2 group.2.1 cache models
    let headRun := markedTowerSourceRecursiveRootGroup plain proper group.1 group.2.2 group.2.1 cache
    have tail := ih headRun.2 head.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (head.2.2 member)⟩
    change (headRun.1/(Factorial group.2.1 : Int)).toNat+_=_
    rw [head.1,tail.1]
    rfl

noncomputable def markedTowerSourceRecursiveRootCensus (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) : Nat×MarkedTowerSourceRootCache :=
  markedTowerSourceRecursiveRootGroups plain proper (markedTowerNativeRootGroups plain proper) cache

theorem marked_tower_source_root_ENTIRE_recursive_census_execution (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceRecursiveRootCensus plain proper cache
    run.1=markedTowerNativeRootKeyFirstCensus plain proper ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have run := marked_tower_source_root_ENTIRE_recursive_groups_execution
    plain proper (markedTowerNativeRootGroups plain proper) cache models
  refine ⟨run.1.trans ?_,run.2⟩
  unfold markedTowerNativeRootGroups markedTowerNativeRootKeyFirstCensus
  simp only [flat_map_weight_sum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  have sigmaBound := List.mem_range.mp sigmaMember
  have singBound := List.mem_range.mp singMember
  have positive := marked_tower_native_root_ENTIRE_key_first_accumulator_nonnegative
    plain proper sigma sing j (by omega) (by omega)
  rw [←Int.toNat_of_nonneg positive,←Int.natCast_ediv,Int.toNat_natCast]
  simp only [Int.toNat_natCast]

/-- ENTIRE original physical root census using actual warm R and actual warm M
    at EVERY recursive W level, rather than a native M-table oracle. -/
theorem marked_tower_source_root_ENTIRE_recursive_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceRecursiveRootCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have run := marked_tower_source_root_ENTIRE_recursive_census_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length cache models
  exact ⟨run.1.trans (marked_tower_original_root_ENTIRE_key_first_actual_children_census vertices header marks).symm,run.2⟩

end ReducibleFlow.Formal


-- FR525: actual division assertions and flat-first complete-selector correspondence.

namespace ReducibleFlow.Formal
open Classical

/-- The complete temporary dictionary keeps one row per actual histogram. -/
theorem marked_tower_source_W_tmp_ENTIRE_unique (size marks : Nat) (em : Bool)
    (positive : 0<size) (fuel : Nat) (enough : size≤fuel)
    (sigma sing j depth : Nat) (cache : MarkedTowerSourceRootCache)
    (models : MarkedTowerSourceRecursiveCacheModels cache) :
    (((markedTowerSourceWTmp (markedTowerSourceWFuel fuel) size marks em sigma sing j depth cache).1).map Prod.fst).Nodup := by
  have run := marked_tower_source_W_tmp_ENTIRE_execution (markedTowerSourceWFuel fuel) size marks em positive
    (fun child small childMarks childEntry childDepth =>
      marked_tower_source_W_fuel_ENTIRE_execution fuel child childMarks childEntry childDepth (by omega))
    sigma sing j depth cache models
  apply (run.1.map Prod.fst).nodup_iff.mpr
  unfold markedTowerNativeWMProductionTmpWith
  split
  · exact List.nodup_nil
  · exact marked_tower_ENTIRE_literal_histogram_accumulation_unique _

/-- Every actual complete temporary value, after the warm M query and all
    child calls, satisfies the literal whole-group factorial assertion. -/
theorem marked_tower_source_W_tmp_ENTIRE_actual_divmod
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (fuel : Nat) (enough : size≤fuel) (sigma sing j depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (sigmaBound : sigma<marks-bitValue em+1) (arityBound : j<marks-bitValue em+1)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceWTmp (markedTowerSourceWFuel fuel) size marks em sigma sing j (depth+1) cache
    let v := standaloneCfgDictionaryRead run.1 hist
    v % (Factorial j : Int)=0 ∧
      v / (Factorial j : Int)=
        (markedTowerNumericWDictionaryDynamicNumerator size marks em sigma j sing (depth+1) hist / Factorial j : Nat) ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have positive : 0<size := by
    cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState <;> omega
  have run := marked_tower_source_W_tmp_ENTIRE_execution (markedTowerSourceWFuel fuel) size marks em positive
    (fun child small childMarks childEntry childDepth =>
      marked_tower_source_W_fuel_ENTIRE_execution fuel child childMarks childEntry childDepth (by omega))
    sigma sing j (depth+1) cache models
  have unique : ((markedTowerNativeWMProductionTmpWith markedTowerNativeWProduction size marks em sigma sing j (depth+1)).map Prod.fst).Nodup := by
    unfold markedTowerNativeWMProductionTmpWith
    split
    · exact List.nodup_nil
    · exact marked_tower_ENTIRE_literal_histogram_accumulation_unique _
  have read := marked_tower_source_dictionary_ENTIRE_permutation_read _ _ run.1 unique hist
  have same := marked_tower_native_ENTIRE_production_tmp_With_smaller_read_congr
    markedTowerNativeWProduction (markedTowerNativeWProductionFuel size) size marks em positive sigma sing j (depth+1)
    (by
      intro child small childMarks childEntry childDepth _ observe
      exact congrArg (fun table => weightedTableObservation table observe)
        (marked_tower_native_ENTIRE_recursive_production_fuel_table_stable
          child size child childMarks childEntry childDepth (Nat.le_refl child) (by omega))) hist
  have divides := marked_tower_native_ENTIRE_recursive_production_tmp_divmod_no_remainder
    size size marks em validState (by omega) sigma sing j depth hist sigmaBound arityBound
  exact ⟨by rw [read,same]; exact divides.1,
    by rw [read,same]; exact divides.2,run.2⟩

/-- This is the assertion on the rows actually traversed by divmod, including
    any retained zero-valued row; it is not only an observation identity. -/
theorem marked_tower_source_W_tmp_ENTIRE_every_actual_row_assertion
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (fuel : Nat) (enough : size≤fuel) (sigma sing j depth : Nat)
    (sigmaBound : sigma<marks-bitValue em+1) (arityBound : j<marks-bitValue em+1)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    ∀ row∈(markedTowerSourceWTmp (markedTowerSourceWFuel fuel) size marks em sigma sing j (depth+1) cache).1,
      row.2 % (Factorial j : Int)=0 := by
  intro row member
  have positive : 0<size := by
    cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState <;> omega
  have unique := marked_tower_source_W_tmp_ENTIRE_unique size marks em positive fuel enough sigma sing j (depth+1) cache models
  have read := marked_tower_source_table_ENTIRE_entry_lookup _ unique row member
  rw [←standalone_cfg_dictionary_read_whole_lookup _ unique] at read
  rw [←read]
  exact (marked_tower_source_W_tmp_ENTIRE_actual_divmod size marks em validState fuel enough sigma sing j depth row.1
    sigmaBound arityBound cache models).1

/-- The actual warm-R/recursive-warm-M root accumulator satisfies the
    source assertion, with the original physical dimension count as quotient. -/
theorem marked_tower_source_root_ENTIRE_actual_group_divmod
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (singBound : sing<(markedTowerNumericProperColorPool vertices header marks false).elements.length+1)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceRecursiveRootGroup
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma sing j cache
    run.1 % (Factorial j : Int)=0 ∧ run.1 / (Factorial j : Int)=
      (markedTowerRootArithmeticDimensionGraphCensus vertices header marks sigma j sing : Int) ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have run := marked_tower_source_root_ENTIRE_recursive_group_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma sing j cache models
  have divides := marked_tower_original_root_ENTIRE_key_first_actual_children_group_divmod
    vertices header marks sigma j sing sigmaBound arityBound singBound
  exact ⟨by rw [run.1]; exact divides.1,by rw [run.1]; exact divides.2,run.2⟩

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- The flat contribution executes the actual warm zero-child R query before
    the nonflat groups; its level-state update is retained. -/
noncomputable def markedTowerSourceFlatRootCensus (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) : Nat×MarkedTowerSourceRootCache :=
  let run := markedTowerSourceRCached (plain+proper) proper 0 cache.levels
  ((weightedTableObservation run.1 (fun _ => 1)).toNat,⟨run.2,cache.w⟩)

theorem marked_tower_source_flat_root_ENTIRE_execution (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceFlatRootCensus plain proper cache
    run.1=markedTowerNativeFlatRootCount plain proper ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ run.2.w=cache.w := by
  have root := marked_tower_source_R_cached_ENTIRE_dictionary (plain+proper) proper 0 cache.levels models.1
  have value : weightedTableObservation (markedTowerSourceRCached (plain+proper) proper 0 cache.levels).1
      (fun _ => 1)=(markedTowerNativeFlatRootCount plain proper : Int) := by
    rw [marked_tower_source_table_ENTIRE_permutation_observation _ _ root.1,
      marked_tower_source_R_cold_ENTIRE_sparse_native_observation]
    unfold markedTowerNativeFlatRootCount
    simp only [Int.mul_one,List.map_map,Function.comp_def]
    exact sum_map_nat_cast _ _
  exact ⟨by change (weightedTableObservation _ _).toNat=_; rw [value,Int.toNat_natCast],⟨root.2,models.2⟩,rfl⟩

noncomputable def markedTowerSourceNonflatRootCensus (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) : Nat×MarkedTowerSourceRootCache :=
  markedTowerSourceRecursiveRootGroups plain proper (markedTowerNativeNonflatRootGroups plain proper) cache

theorem marked_tower_source_nonflat_root_ENTIRE_execution (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceNonflatRootCensus plain proper cache
    run.1=markedTowerNativeNonflatRootCount plain proper ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have run := marked_tower_source_root_ENTIRE_recursive_groups_execution
    plain proper (markedTowerNativeNonflatRootGroups plain proper) cache models
  refine ⟨run.1.trans ?_,run.2⟩
  unfold markedTowerNativeNonflatRootGroups markedTowerNativeNonflatRootCount
  simp only [flat_map_weight_sum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  have sigmaBound := List.mem_range.mp sigmaMember
  have singBound := List.mem_range.mp singMember
  have positive := marked_tower_native_root_ENTIRE_key_first_accumulator_nonnegative
    plain proper sigma sing (j+1) (by omega) (by omega)
  rw [←Int.toNat_of_nonneg positive,←Int.natCast_ediv,Int.toNat_natCast]
  simp only [Int.toNat_natCast]

/-- Actual flat-first source order: warm R flat term, then every positive-J
    group, with the resulting two namespaces passed to the next call. -/
noncomputable def markedTowerSourceSplitRootCensus (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) : Nat×MarkedTowerSourceRootCache :=
  let flat := markedTowerSourceFlatRootCensus plain proper cache
  let nonflat := markedTowerSourceNonflatRootCensus plain proper flat.2
  (flat.1+nonflat.1,nonflat.2)

theorem marked_tower_source_root_ENTIRE_flat_first_execution (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceSplitRootCensus plain proper cache
    run.1=markedTowerNativeRootKeyFirstCensus plain proper ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have flat := marked_tower_source_flat_root_ENTIRE_execution plain proper cache models
  have nonflat := marked_tower_source_nonflat_root_ENTIRE_execution
    plain proper (markedTowerSourceFlatRootCensus plain proper cache).2 flat.2.1
  refine ⟨?_,nonflat.2.1,?_⟩
  · change (markedTowerSourceFlatRootCensus plain proper cache).1+_= _
    rw [flat.1,nonflat.1,marked_tower_native_root_ENTIRE_flat_nonflat_split]
  · rw [←flat.2.2]; exact nonflat.2.2

/-- Both original disjoint graph stocks are counted by the actual warm-R,
    recursively warm-M flat-first execution, with their full physical domain. -/
theorem marked_tower_source_root_ENTIRE_flat_first_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceSplitRootCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have run := marked_tower_source_root_ENTIRE_flat_first_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length cache models
  exact ⟨run.1.trans (marked_tower_original_root_ENTIRE_key_first_actual_children_census vertices header marks).symm,run.2⟩

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Arbitrary original selfcore requests share the actual R/M and W states. -/
noncomputable def markedTowerSourceSelfcoreRequests :
    List Nat → MarkedTowerSourceRootCache → List Nat×MarkedTowerSourceRootCache
  | [],cache => ([],cache)
  | n::orders,cache =>
    let head := markedTowerSourceSplitRootCensus (n-2) 1 cache
    let tail := markedTowerSourceSelfcoreRequests orders head.2
    (head.1::tail.1,tail.2)

theorem marked_tower_source_selfcore_ENTIRE_requests_execution
    (orders : List Nat) (domain : ∀ n,n∈orders → 2≤n)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceSelfcoreRequests orders cache
    run.1=orders.map OeisLabeledSelfcoreNumber ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  induction orders generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons n orders ih =>
    have head := marked_tower_source_root_ENTIRE_flat_first_execution (n-2) 1 cache models
    have count := marked_tower_native_selfcore_ENTIRE_root_count n (domain n (by simp))
    let headRun := markedTowerSourceSplitRootCensus (n-2) 1 cache
    have tail := ih (fun n member => domain n (List.mem_cons_of_mem _ member)) headRun.2 head.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (head.2.2 member)⟩
    change headRun.1::_=_
    rw [head.1,count,tail.1]
    rfl

/-- Inclusive offset-two requests retain both actual namespaces. -/
noncomputable def markedTowerSourceSelfcoreIntegerSequence (nmax : Int)
    (cache : MarkedTowerSourceRootCache) : List Nat×MarkedTowerSourceRootCache :=
  if nmax<2 then ([],cache)
  else markedTowerSourceSelfcoreRequests (List.range' 2 (nmax.toNat-1)) cache

theorem marked_tower_source_selfcore_ENTIRE_inclusive_execution
    (nmax : Int) (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceSelfcoreIntegerSequence nmax cache
    run.1=(List.range' 2 (nmax.toNat-1)).map OeisLabeledSelfcoreNumber ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  unfold markedTowerSourceSelfcoreIntegerSequence
  by_cases small : nmax<2
  · rw [ite_eq_left small]
    have empty : nmax.toNat-1=0 := by omega
    rw [empty,List.range'_zero,List.map_nil]
    exact ⟨rfl,models,fun _ member => member⟩
  · rw [ite_eq_right small]
    apply marked_tower_source_selfcore_ENTIRE_requests_execution _ ?_ cache models
    intro n included
    exact ((selfcore_source_actual_integer_ENTIRE_inclusive_range nmax n).mp included).1

/-- The complete six-output selector's actual selfcore slice and warm
    recursive R/M/W execution return the same inclusive original graph counts.
    Each execution retains its own modeled state; this does not identify the
    heterogeneous context dictionary with the two recursive namespaces. -/
theorem marked_tower_source_selfcore_ENTIRE_complete_selector_execution
    {Other : Type} (nmax : Int) (cache : MarkedTowerSourceRootCache)
    (models : MarkedTowerSourceRecursiveCacheModels cache)
    (state : ValidHeaderCompleteSelectorState Other) (valid : ValidHeaderCompleteSelectorModels state) :
    let root := markedTowerSourceSelfcoreIntegerSequence nmax cache
    ∃ values updated,validHeaderCompleteSelector "labeled_reducible_selfcores" nmax state=
      some (.ok (values,updated)) ∧
      values=root.1.map (fun n : Nat => (n : Int)) ∧
      ValidHeaderCompleteSelectorModels updated ∧
      updated.elections=state.elections ∧ updated.strong=state.strong ∧
      MarkedTowerSourceRecursiveCacheModels root.2 ∧ cache.w ⊆ root.2.w := by
  obtain ⟨values,updated,run,counted,updatedModels,boundary⟩ :=
    selfcore_source_actual_integer_ENTIRE_sequence_count_models nmax state.selfcore valid.2.2.1 valid.2.2.2
  have root := marked_tower_source_selfcore_ENTIRE_inclusive_execution nmax cache models
  refine ⟨values,{state with selfcore := updated},?_,?_,
    ⟨valid.1,valid.2.1,updatedModels,boundary⟩,rfl,rfl,root.2⟩
  · change ((selfcoreSourceActualIntegerSequence nmax state.selfcore).map
      (fun result => (result.1,{state with selfcore := result.2}))).map Except.ok=_
    rw [run]; rfl
  · rw [root.1,List.map_map]
    exact counted

/-- The exported table agrees at every inclusive order with the actual
    flat-first warm-R and recursively warm-M/W execution. -/
theorem marked_tower_source_selfcore_ENTIRE_native_table_execution
    (nmax : Int) (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let root := markedTowerSourceSelfcoreIntegerSequence nmax cache
    OeisLabeledSelfcoreNativeTable nmax=root.1.map (fun n : Nat => (n : Int)) ∧
      validHeaderCompleteSelectorNativeTable .selfcore nmax=root.1.map (fun n : Nat => (n : Int)) ∧
      MarkedTowerSourceRecursiveCacheModels root.2 ∧ cache.w ⊆ root.2.w := by
  have root := marked_tower_source_selfcore_ENTIRE_inclusive_execution nmax cache models
  refine ⟨?_,?_,root.2⟩
  · rw [selfcore_source_actual_ENTIRE_native_table,root.1,List.map_map]
    rfl
  · rw [valid_header_complete_selector_ALL_six_native_tables,root.1,List.map_map]
    simp only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber]
    congr 2

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- The flat source with positive marks sums the raw G dictionary. The
    zero-child R route proved earlier has the same count, but its ordered
    expansion is not an operation performed by this source branch. -/
noncomputable def markedTowerSourceRawFlatRootCensus (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) : Nat×MarkedTowerSourceRootCache :=
  let run := markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource [])
    (plain+proper) proper 0 false cache.levels
  ((weightedTableObservation run.1 (fun _ => 1)).toNat,⟨run.2,cache.w⟩)

theorem marked_tower_native_flat_root_ENTIRE_raw_total (plain proper : Nat) :
    markedTowerNativeFlatRootCount plain proper=
      levelRefinedNativeTotal (plain+proper) proper 0 false := by
  let listing := levelNumericInputListing (plain+proper) proper 0 false
  let colors := levelNumericInputColorSpec (plain+proper) proper 0 false
  let indexing := (finLabelIso (level_numeric_input_child_count (plain+proper) proper 0 false)).trans
    (levelCanonicalChildVertexLabels (plain+proper) proper 0 false)
  have root := level_root_named_input_sparse_total_count listing colors indexing
  have raw := level_marked_input_native_total_count listing colors
  have guard : proper+0+bitValue false≤plain+proper := by simp [bitValue]
  have size := level_numeric_input_parent_size (plain+proper) proper 0 false guard
  have positive := finite_listing_positive listing (levelNumericInputEntry (plain+proper) proper 0 false)
  have length : listing.elements.length=plain+proper+1 := by
    change listing.elements.length-1=plain+proper at size
    omega
  rw [length,level_numeric_input_mark_count,level_numeric_input_child_count] at root
  rw [size,level_numeric_input_mark_count,level_numeric_input_child_count,level_numeric_input_return_flag] at raw
  exact root.symm.trans raw

theorem marked_tower_source_raw_flat_root_ENTIRE_execution (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceRawFlatRootCensus plain proper cache
    run.1=markedTowerNativeFlatRootCount plain proper ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ run.2.w=cache.w := by
  have raw := marked_tower_level_assembly_cached_ENTIRE_warm_dictionary
    (plain+proper) proper 0 false cache.levels models.1
  have value : weightedTableObservation
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource [])
        (plain+proper) proper 0 false cache.levels).1 (fun _ => 1)=
      (markedTowerNativeFlatRootCount plain proper : Int) := by
    rw [weighted_table_lookup_observation_ext _ _ raw.1.2.1,
      marked_tower_level_reduced_dictionary_ENTIRE_observation]
    simp only [Int.mul_one]
    rw [sum_map_nat_cast]
    congr 1
    rw [level_refined_native_reduced_return_sparse_weight,
      level_numeric_reduced_return_totals_equal,marked_tower_native_flat_root_ENTIRE_raw_total]
  exact ⟨by change (weightedTableObservation _ _).toNat=_; rw [value,Int.toNat_natCast],
    ⟨raw.2,models.2⟩,rfl⟩

/-- Literal raw-flat execution and the earlier count-equivalent R route
    preserve exactly the same two cache states, on every modeled input. -/
theorem marked_tower_source_raw_flat_root_ENTIRE_old_route_equality (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    markedTowerSourceRawFlatRootCensus plain proper cache=markedTowerSourceFlatRootCensus plain proper cache := by
  apply Prod.ext
  · exact (marked_tower_source_raw_flat_root_ENTIRE_execution plain proper cache models).1.trans
      (marked_tower_source_flat_root_ENTIRE_execution plain proper cache models).1.symm
  · rfl

/-- The root source tests the mark/size guards, queries R, skips empty R,
    then tests the label factor before executing any child. In particular a
    zero label factor retains the R cache update. Only positive J is called. -/
noncomputable def markedTowerSourceLiteralRootGroup (plain proper sigma sing j : Nat)
    (cache : MarkedTowerSourceRootCache) : Int×MarkedTowerSourceRootCache :=
  if proper-sigma<j ∨ plain+proper-sigma-sing<2*j then (0,cache) else
  let root := markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels
  let updated : MarkedTowerSourceRootCache := ⟨root.2,cache.w⟩
  if root.1=[] then (0,updated) else
  let lf := Binomial plain sing*Binomial proper sigma
  if lf=0 then (0,updated) else
  let run := markedTowerSourceRecursiveRootRTraversal (plain+proper+1) (plain+proper-sigma-sing)
    (proper-sigma) (plain-sing) root.1 updated
  ((lf : Int)*run.1,run.2)

theorem marked_tower_source_literal_root_group_ENTIRE_execution (plain proper sigma sing j : Nat)
    (positive : 0<j) (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceLiteralRootGroup plain proper sigma sing j cache
    run.1=markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  unfold markedTowerSourceLiteralRootGroup
  by_cases rejected : proper-sigma<j ∨ plain+proper-sigma-sing<2*j
  · rw [ite_eq_left rejected]
    exact ⟨(marked_tower_native_root_ENTIRE_key_first_early_rejection plain proper sigma sing j
      (Or.inr rejected)).symm,models,fun _ member => member⟩
  · rw [ite_eq_right rejected]
    have root := marked_tower_source_R_cached_ENTIRE_dictionary (sing+sigma+j) sigma j cache.levels models.1
    let table := (markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels).1
    let updated : MarkedTowerSourceRootCache :=
      ⟨(markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels).2,cache.w⟩
    have updatedModels : MarkedTowerSourceRecursiveCacheModels updated := ⟨root.2,models.2⟩
    have observation : ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*
        weightedTableObservation table (fun degrees => standaloneCfgDictionaryRead
          (markedTowerNativeChildrenDictionary 0 (degrees.map (fun t => (t,false)))
            (plain+proper-sigma-sing) (proper-sigma) (plain-sing)) (fun i => Fin.elim0 i))=
        markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing j := by
      rw [marked_tower_source_table_ENTIRE_permutation_observation _ _ root.1,
        marked_tower_source_R_cold_ENTIRE_root_production_observation]
      rfl
    by_cases empty : table=[]
    · rw [ite_eq_left empty]
      refine ⟨?_,updatedModels,fun _ member => member⟩
      rw [empty] at observation
      simpa only [weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero] using observation
    · rw [ite_eq_right empty]
      by_cases zero : Binomial plain sing*Binomial proper sigma=0
      · rw [ite_eq_left zero]
        refine ⟨?_,updatedModels,fun _ member => member⟩
        rw [zero,Int.natCast_zero,Int.zero_mul] at observation
        exact observation
      · rw [ite_eq_right zero]
        have traversal := marked_tower_source_root_ENTIRE_recursive_R_traversal
          (plain+proper+1) (plain+proper-sigma-sing) (proper-sigma) (plain-sing)
          (by omega) table updated updatedModels
        exact ⟨(congrArg (fun z : Int => ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*z)
          traversal.1).trans observation,traversal.2⟩

/-- Unlike the count-pruned stock, the literal loop visits every sing<n.
    Zero label factors can therefore still cause level-cache updates. -/
def markedTowerSourceLiteralRootGroups (plain proper : Nat) : List (Nat×Nat×Nat) :=
  (List.range (proper+1)).flatMap (fun sigma =>
    (List.range proper).flatMap (fun j =>
      (List.range (plain+proper+1)).map (fun sing => (sigma,j+1,sing))))

noncomputable def markedTowerSourceLiteralRootGroupRun (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerSourceRootCache → Nat×MarkedTowerSourceRootCache
  | [],cache => (0,cache)
  | group::groups,cache =>
    let head := markedTowerSourceLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache
    let tail := markedTowerSourceLiteralRootGroupRun plain proper groups head.2
    ((head.1/(Factorial group.2.1 : Int)).toNat+tail.1,tail.2)

theorem marked_tower_source_literal_root_groups_ENTIRE_execution (plain proper : Nat)
    (groups : List (Nat×Nat×Nat)) (positive : ∀ g∈groups,0<g.2.1)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceLiteralRootGroupRun plain proper groups cache
    run.1=(groups.map (fun g => (markedTowerNativeRootKeyFirstAccumulator plain proper
      g.1 g.2.2 g.2.1/(Factorial g.2.1 : Int)).toNat)).sum ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  induction groups generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member⟩
  | cons group groups ih =>
    have head := marked_tower_source_literal_root_group_ENTIRE_execution
      plain proper group.1 group.2.2 group.2.1 (positive group (by simp)) cache models
    let headRun := markedTowerSourceLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache
    have tail := ih (fun g member => positive g (List.mem_cons_of_mem _ member)) headRun.2 head.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2 (head.2.2 member)⟩
    change (headRun.1/(Factorial group.2.1 : Int)).toNat+_=_
    rw [head.1,tail.1]
    rfl

theorem marked_tower_source_literal_root_groups_ENTIRE_count (plain proper : Nat) :
    ((markedTowerSourceLiteralRootGroups plain proper).map (fun g =>
      (markedTowerNativeRootKeyFirstAccumulator plain proper g.1 g.2.2 g.2.1 /
        (Factorial g.2.1 : Int)).toNat)).sum=markedTowerNativeNonflatRootCount plain proper := by
  unfold markedTowerSourceLiteralRootGroups markedTowerNativeNonflatRootCount
  simp only [flat_map_weight_sum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sigma sigmaMember
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  let weight := fun sing =>
    (markedTowerNativeRootKeyFirstAccumulator plain proper sigma sing (j+1)/(Factorial (j+1) : Int)).toNat
  have tailZero : ∀ sing,plain+1≤sing → weight sing=0 := by
    intro sing large
    dsimp [weight]
    rw [markedTowerNativeRootKeyFirstAccumulator,binomial_above plain sing (by omega),
      Nat.zero_mul,Int.natCast_zero,Int.zero_mul,Int.zero_ediv,Int.toNat_zero]
  have extend : ∀ delta,((List.range (plain+1+delta)).map weight).sum=
      ((List.range (plain+1)).map weight).sum := by
    intro delta
    induction delta with
    | zero => rfl
    | succ delta ih =>
      rw [Nat.add_succ,List.range_succ,List.map_append,List.sum_append]
      simp only [List.map_singleton,List.sum_cons,List.sum_nil,
        tailZero (plain+1+delta) (by omega),Nat.add_zero,ih]
  change ((List.range (plain+proper+1)).map weight).sum=_
  rw [show plain+proper+1=plain+1+proper by omega,extend]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sing singMember
  have sigmaBound := List.mem_range.mp sigmaMember
  have singBound := List.mem_range.mp singMember
  have nonnegative := marked_tower_native_root_ENTIRE_key_first_accumulator_nonnegative
    plain proper sigma sing (j+1) (by omega) (by omega)
  dsimp [weight]
  rw [←Int.toNat_of_nonneg nonnegative,←Int.natCast_ediv,Int.toNat_natCast]
  simp only [Int.toNat_natCast]

/-- No-disk positive-mark root branch: literal raw flat sum first, then
    ALL literal sigma/J/sing visits with their actual skip/cache schedule. -/
noncomputable def markedTowerSourceLiteralRootCensus (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) : Nat×MarkedTowerSourceRootCache :=
  let flat := markedTowerSourceRawFlatRootCensus plain proper cache
  let nonflat := markedTowerSourceLiteralRootGroupRun plain proper
    (markedTowerSourceLiteralRootGroups plain proper) flat.2
  (flat.1+nonflat.1,nonflat.2)

theorem marked_tower_source_literal_root_ENTIRE_execution (plain proper : Nat)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceLiteralRootCensus plain proper cache
    run.1=markedTowerNativeRootKeyFirstCensus plain proper ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have flat := marked_tower_source_raw_flat_root_ENTIRE_execution plain proper cache models
  have positive : ∀ g∈markedTowerSourceLiteralRootGroups plain proper,0<g.2.1 := by
    intro g member
    obtain ⟨sigma,_,rest⟩ := List.mem_flatMap.mp member
    obtain ⟨j,_,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨sing,_,rfl⟩ := List.mem_map.mp rest
    exact Nat.zero_lt_succ j
  have nonflat := marked_tower_source_literal_root_groups_ENTIRE_execution plain proper
    (markedTowerSourceLiteralRootGroups plain proper) positive
    (markedTowerSourceRawFlatRootCensus plain proper cache).2 flat.2.1
  refine ⟨?_,nonflat.2.1,?_⟩
  · change (markedTowerSourceRawFlatRootCensus plain proper cache).1+_= _
    rw [flat.1,nonflat.1,marked_tower_source_literal_root_groups_ENTIRE_count,
      marked_tower_native_root_ENTIRE_flat_nonflat_split]
  · rw [←flat.2.2]; exact nonflat.2.2

theorem marked_tower_source_literal_root_ENTIRE_original_graph_census
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceLiteralRootCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w := by
  have run := marked_tower_source_literal_root_ENTIRE_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length cache models
  exact ⟨run.1.trans (marked_tower_original_root_ENTIRE_key_first_actual_children_census vertices header marks).symm,run.2⟩

/-- The zero-factor branch retains the real R update and performs no W
    child traversal, including when sing exceeds the free-label pool. -/
theorem marked_tower_source_literal_root_group_ENTIRE_zero_factor_state
    (plain proper sigma sing j : Nat)
    (notRejected : ¬(proper-sigma<j ∨ plain+proper-sigma-sing<2*j))
    (zero : Binomial plain sing*Binomial proper sigma=0)
    (cache : MarkedTowerSourceRootCache) :
    markedTowerSourceLiteralRootGroup plain proper sigma sing j cache=
      (0,⟨(markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels).2,cache.w⟩) := by
  unfold markedTowerSourceLiteralRootGroup
  rw [ite_eq_right notRejected]
  dsimp only
  split <;> rfl

theorem marked_tower_source_literal_root_group_ENTIRE_original_divmod
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma j sing : Nat) (positive : 0<j)
    (sigmaBound : sigma<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (arityBound : j<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let run := markedTowerSourceLiteralRootGroup
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma sing j cache
    run.1%(Factorial j : Int)=0 ∧
      (sing≤(markedTowerNumericProperColorPool vertices header marks false).elements.length →
        run.1/(Factorial j : Int)=
          (markedTowerRootArithmeticDimensionGraphCensus vertices header marks sigma j sing : Int)) ∧
      ((markedTowerNumericProperColorPool vertices header marks false).elements.length<sing → run.1=0) := by
  have run := marked_tower_source_literal_root_group_ENTIRE_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma sing j positive cache models
  dsimp only
  rw [run.1]
  by_cases within : sing≤(markedTowerNumericProperColorPool vertices header marks false).elements.length
  · have divides := marked_tower_original_root_ENTIRE_key_first_actual_children_group_divmod
      vertices header marks sigma j sing sigmaBound arityBound (by omega)
    exact ⟨divides.1,fun _ => divides.2,fun outside => False.elim (by omega)⟩
  · have zero : markedTowerNativeRootKeyFirstAccumulator
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length sigma sing j=0 := by
      rw [markedTowerNativeRootKeyFirstAccumulator,binomial_above _ sing (by omega),
        Nat.zero_mul,Int.natCast_zero,Int.zero_mul]
    rw [zero]
    exact ⟨Int.zero_emod _,fun inside => False.elim (by omega),fun _ => rfl⟩

/-- The parent assertions are checked at the actual evolving intermediate
    states, rather than at independently reset caches. -/
noncomputable def MarkedTowerSourceLiteralRootParentAssertions (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerSourceRootCache → Prop
  | [],_ => True
  | group::groups,cache =>
    let head := markedTowerSourceLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache
    head.1%(Factorial group.2.1 : Int)=0 ∧
      MarkedTowerSourceLiteralRootParentAssertions plain proper groups head.2

theorem marked_tower_source_literal_root_groups_ENTIRE_actual_parent_assertions
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (groups : List (Nat×Nat×Nat))
    (bounds : ∀ g∈groups,0<g.2.1 ∧
      g.1<(markedTowerNumericProperColorPool vertices header marks true).elements.length+1 ∧
      g.2.1<(markedTowerNumericProperColorPool vertices header marks false).elements.length+
        (markedTowerNumericProperColorPool vertices header marks true).elements.length+1)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    MarkedTowerSourceLiteralRootParentAssertions
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length groups cache := by
  induction groups generalizing cache with
  | nil => trivial
  | cons group groups ih =>
    have bound := bounds group (by simp)
    have head := marked_tower_source_literal_root_group_ENTIRE_execution
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length
      group.1 group.2.2 group.2.1 bound.1 cache models
    exact ⟨(marked_tower_source_literal_root_group_ENTIRE_original_divmod vertices header marks
      group.1 group.2.1 group.2.2 bound.1 bound.2.1 bound.2.2 cache models).1,
      ih (fun g member => bounds g (List.mem_cons_of_mem _ member)) _ head.2.1⟩

/-- Complete original graph census and every actual parent assertion for
    the literal no-disk root branch, including zero-factor sing visits. -/
theorem marked_tower_source_literal_root_ENTIRE_original_execution_assertions
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerSourceRootCache) (models : MarkedTowerSourceRecursiveCacheModels cache) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let flat := markedTowerSourceRawFlatRootCensus plain proper cache
    let run := markedTowerSourceLiteralRootCensus plain proper cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerSourceRecursiveCacheModels run.2 ∧ cache.w ⊆ run.2.w ∧
      MarkedTowerSourceLiteralRootParentAssertions plain proper
        (markedTowerSourceLiteralRootGroups plain proper) flat.2 := by
  have flat := marked_tower_source_raw_flat_root_ENTIRE_execution
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length cache models
  have run := marked_tower_source_literal_root_ENTIRE_original_graph_census vertices header marks cache models
  refine ⟨run.1,run.2.1,run.2.2,?_⟩
  apply marked_tower_source_literal_root_groups_ENTIRE_actual_parent_assertions vertices header marks _ ?_ _ flat.2.1
  intro g member
  obtain ⟨sigma,sigmaMember,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨sing,_,rfl⟩ := List.mem_map.mp rest
  have sigmaBound := List.mem_range.mp sigmaMember
  have arityBound := List.mem_range.mp jMember
  exact ⟨Nat.zero_lt_succ j,sigmaBound,by dsimp only; omega⟩

end ReducibleFlow.Formal

-- FR527: literal heterogeneous W operations throughout warm-M recursion.

namespace ReducibleFlow.Formal
open Classical

/-- A shared dictionary with arbitrary foreign keys and payloads. The foreign
    key type includes scalar and tuple keys outside the W namespace. -/
abbrev MarkedTowerContextDictionary (K V : Type) :=
  List (Sum (K×V) MarkedTowerWCacheEntry)

noncomputable def markedTowerContextWView {K V : Type} :
    MarkedTowerContextDictionary K V → MarkedTowerWCache
  | [] => []
  | .inl _::rest => markedTowerContextWView rest
  | .inr entry::rest => entry::markedTowerContextWView rest

def markedTowerContextForeignView {K V : Type} :
    MarkedTowerContextDictionary K V → List (K×V)
  | [] => []
  | .inl entry::rest => entry::markedTowerContextForeignView rest
  | .inr _::rest => markedTowerContextForeignView rest

noncomputable def markedTowerContextFindW {K V : Type} (key : MarkedTowerWCacheKey) :
    MarkedTowerContextDictionary K V → Option (FiniteWeightedTable (Fin key.2.2.2 → Nat))
  | [] => none
  | .inl _::rest => markedTowerContextFindW key rest
  | .inr entry::rest => if same : entry.1=key then some (same ▸ entry.2)
      else markedTowerContextFindW key rest

noncomputable def markedTowerContextStoreW {K V : Type} (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable (Fin key.2.2.2 → Nat)) (cache : MarkedTowerContextDictionary K V) :
    MarkedTowerContextDictionary K V :=
  .inr ⟨key,table⟩::cache.filter (fun entry => match entry with
    | .inl _ => true
    | .inr value => decide (value.1≠key))

/-- The lower lvl/mapped/asm/dptree execution and the heterogeneous _tt_state
    coexist. No projection/reassembly implements recursive W updates. -/
structure MarkedTowerSourceContext (K V : Type) where
  levels : MarkedTowerLevelSourceCache
  tt : MarkedTowerContextDictionary K V

noncomputable def markedTowerSourceContextView {K V : Type} (cache : MarkedTowerSourceContext K V) :
    MarkedTowerSourceRootCache := ⟨cache.levels,markedTowerContextWView cache.tt⟩

section ContextExecution
variable {K V : Type}

theorem marked_tower_context_ENTIRE_lookup (key : MarkedTowerWCacheKey)
    (cache : MarkedTowerContextDictionary K V) :
    markedTowerContextFindW key cache=markedTowerWCacheFind key (markedTowerContextWView cache) := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | inl entry => exact ih
    | inr entry =>
      simp only [markedTowerContextFindW,markedTowerContextWView,markedTowerWCacheFind]
      split <;> simp_all

theorem marked_tower_context_ENTIRE_assignment (key : MarkedTowerWCacheKey)
    (table : FiniteWeightedTable (Fin key.2.2.2 → Nat)) (cache : MarkedTowerContextDictionary K V) :
    markedTowerContextWView (markedTowerContextStoreW key table cache)=
        markedTowerWCacheStore key table (markedTowerContextWView cache) ∧
      markedTowerContextForeignView (markedTowerContextStoreW key table cache)=
        markedTowerContextForeignView cache := by
  have filtered :
      markedTowerContextWView (cache.filter (fun entry => match entry with
        | .inl _ => true | .inr value => decide (value.1≠key)))=
          (markedTowerContextWView cache).filter (fun entry => decide (entry.1≠key)) ∧
      markedTowerContextForeignView (cache.filter (fun entry => match entry with
        | .inl _ => true | .inr value => decide (value.1≠key)))=markedTowerContextForeignView cache := by
    induction cache with
    | nil => exact ⟨rfl,rfl⟩
    | cons entry rest ih =>
      cases entry with
      | inl entry =>
        simpa only [List.filter_cons,ite_true,markedTowerContextWView,markedTowerContextForeignView]
          using (And.intro ih.1 (congrArg (List.cons entry) ih.2))
      | inr entry =>
        by_cases same : entry.1=key
        · simp only [same,ne_eq,not_true_eq_false,decide_false,List.filter_cons_of_neg,
            Bool.false_eq_true,not_false_eq_true,markedTowerContextWView,markedTowerContextForeignView]
          exact ih
        · simp only [same,ne_eq,not_false_eq_true,decide_true,List.filter_cons_of_pos,
            markedTowerContextWView,markedTowerContextForeignView]
          exact ⟨congrArg (List.cons entry) ih.1,ih.2⟩
  exact ⟨congrArg (List.cons (⟨key,table⟩ : MarkedTowerWCacheEntry)) filtered.1,filtered.2⟩

/-- Exact value, both active caches, and every foreign dictionary entry are
    coupled at the completion of each individual subexecution. -/
def MarkedTowerContextRunSimulates {A : Type}
    (actual : MarkedTowerSourceContext K V → A×MarkedTowerSourceContext K V)
    (split : MarkedTowerSourceRootCache → A×MarkedTowerSourceRootCache) : Prop :=
  ∀ cache, (actual cache).1=(split (markedTowerSourceContextView cache)).1 ∧
    markedTowerSourceContextView (actual cache).2=(split (markedTowerSourceContextView cache)).2 ∧
    markedTowerContextForeignView (actual cache).2.tt=markedTowerContextForeignView cache.tt

def markedTowerContextPure {A : Type} (value : A) (cache : MarkedTowerSourceContext K V) := (value,cache)

def markedTowerContextBind {A B : Type}
    (run : MarkedTowerSourceContext K V → A×MarkedTowerSourceContext K V)
    (next : A → MarkedTowerSourceContext K V → B×MarkedTowerSourceContext K V)
    (cache : MarkedTowerSourceContext K V) :=
  let first := run cache
  next first.1 first.2

def markedTowerContextFlatMap {I A : Type}
    (branch : I → MarkedTowerSourceContext K V → List A×MarkedTowerSourceContext K V) :
    List I → MarkedTowerSourceContext K V → List A×MarkedTowerSourceContext K V
  | [],cache => ([],cache)
  | first::rest,cache =>
    let head := branch first cache
    let tail := markedTowerContextFlatMap branch rest head.2
    (head.1++tail.1,tail.2)

theorem marked_tower_context_ENTIRE_pure {A : Type} (value : A) :
    MarkedTowerContextRunSimulates (K:=K) (V:=V) (markedTowerContextPure value) (markedTowerSourceStatePure value) :=
  fun _ => ⟨rfl,rfl,rfl⟩

theorem marked_tower_context_ENTIRE_bind {A B : Type}
    (run : MarkedTowerSourceContext K V → A×MarkedTowerSourceContext K V)
    (reference : MarkedTowerSourceRootCache → A×MarkedTowerSourceRootCache)
    (next : A → MarkedTowerSourceContext K V → B×MarkedTowerSourceContext K V)
    (after : A → MarkedTowerSourceRootCache → B×MarkedTowerSourceRootCache)
    (first : MarkedTowerContextRunSimulates run reference)
    (second : ∀ a,MarkedTowerContextRunSimulates (next a) (after a)) :
    MarkedTowerContextRunSimulates (markedTowerContextBind run next) (markedTowerSourceStateBind reference after) := by
  intro cache
  have head := first cache
  have tail := second (run cache).1 (run cache).2
  dsimp only [markedTowerContextBind,markedTowerSourceStateBind]
  rw [head.2.1] at tail
  refine ⟨?_,?_,tail.2.2.trans head.2.2⟩
  · simpa only [head.1] using tail.1
  · simpa only [head.1] using tail.2.1

theorem marked_tower_context_ENTIRE_flatMap {I A : Type}
    (branch : I → MarkedTowerSourceContext K V → List A×MarkedTowerSourceContext K V)
    (reference : I → MarkedTowerSourceRootCache → List A×MarkedTowerSourceRootCache)
    (correct : ∀ i,MarkedTowerContextRunSimulates (branch i) (reference i)) (rows : List I) :
    MarkedTowerContextRunSimulates (markedTowerContextFlatMap branch rows)
      (markedTowerSourceStateFlatMap reference rows) := by
  induction rows with
  | nil => exact fun _ => ⟨rfl,rfl,rfl⟩
  | cons row rows ih =>
    intro cache
    have head := correct row cache
    have tail := ih (branch row cache).2
    dsimp only [markedTowerContextFlatMap,markedTowerSourceStateFlatMap]
    rw [head.2.1] at tail
    exact ⟨by rw [head.1,tail.1],tail.2.1,tail.2.2.trans head.2.2⟩

abbrev MarkedTowerContextWQuery (K V : Type) := (size marks : Nat) → Bool → (depth : Nat) →
  MarkedTowerSourceContext K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceContext K V

noncomputable def markedTowerContextMQuery (size mu chi : Nat) (cache : MarkedTowerSourceContext K V) :=
  let run := markedTowerSourceMCached size mu chi cache.levels
  (run.1,{cache with levels:=run.2})

theorem marked_tower_context_M_ENTIRE_simulation (size mu chi : Nat) :
    MarkedTowerContextRunSimulates (K:=K) (V:=V) (markedTowerContextMQuery size mu chi)
      (markedTowerSourceRecursiveMQuery size mu chi) := fun _ => ⟨rfl,rfl,rfl⟩

noncomputable def markedTowerContextWChildrenRec (query : MarkedTowerContextWQuery K V) (depth : Nat) :
    List (Nat×Bool) → Nat → Nat → Nat → (Fin depth → Nat) → Int → MarkedTowerSourceContext K V →
      FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceContext K V
  | [],size,proper,_,acc,weight,cache => (if size=0 ∧ proper=0 then [(acc,weight)] else [],cache)
  | input::inputs,size,proper,free,acc,weight,cache =>
    markedTowerContextFlatMap (fun childSize =>
      markedTowerContextFlatMap (fun childMarks =>
        markedTowerContextFlatMap (fun childEntry =>
          markedTowerContextBind (query childSize childMarks childEntry (depth+1)) (fun sub =>
            markedTowerContextFlatMap (fun entry =>
              markedTowerContextWChildrenRec query depth inputs (size-childSize) (proper-childMarks)
                (free-(childSize-childMarks)) (fun j => acc j+entry.1 j) (weight*entry.2))
              (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input sub)))
          boolListing.elements)
        (List.range' 1 (min proper childSize)))
      (List.range' 2 (size-1)) cache

noncomputable def markedTowerContextWChildrenDictionary (query : MarkedTowerContextWQuery K V) (depth : Nat)
    (inputs : List (Nat×Bool)) (remaining proper free : Nat) :
    MarkedTowerSourceContext K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceContext K V :=
  markedTowerContextBind
    (markedTowerContextWChildrenRec query depth inputs remaining proper free (fun _ => 0) 1)
    (fun entries => markedTowerContextPure (markedTowerHistogramAccumulate entries))

noncomputable def markedTowerContextWMItem (query : MarkedTowerContextWQuery K V)
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat) (entry : MarkedTowerNativeMKey×Int) :
    MarkedTowerSourceContext K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceContext K V :=
  markedTowerContextBind (markedTowerContextWChildrenDictionary query depth entry.1.2
    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))
    (fun combs => markedTowerContextPure (markedTowerNativeWMItemFromChildren size marks em sigma sing depth entry combs))

noncomputable def markedTowerContextWTmp (query : MarkedTowerContextWQuery K V)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerSourceContext K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceContext K V :=
  if MarkedTowerNativeWGroupRejected size marks em sigma sing j then markedTowerContextPure [] else
    markedTowerContextBind (markedTowerContextMQuery (sing+sigma+j+1) sigma j) (fun table =>
      if markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then markedTowerContextPure [] else
        markedTowerContextBind
          (markedTowerContextFlatMap (markedTowerContextWMItem query size marks em sigma sing depth) table)
          (fun entries => markedTowerContextPure (markedTowerHistogramAccumulate entries)))

noncomputable def markedTowerContextWDividedGroup (query : MarkedTowerContextWQuery K V)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerSourceContext K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceContext K V :=
  markedTowerContextBind (markedTowerContextWTmp query size marks em sigma sing j depth)
    (fun entries => markedTowerContextPure (entries.map (fun entry => (entry.1,entry.2/(Factorial j : Int)))))

noncomputable def markedTowerContextWOut (query : MarkedTowerContextWQuery K V)
    (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerSourceContext K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceContext K V :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    markedTowerContextBind (markedTowerContextFlatMap (fun sigma =>
      markedTowerContextFlatMap (fun j =>
        markedTowerContextFlatMap (fun sing => markedTowerContextWDividedGroup query size marks em sigma sing j depth)
          (List.range size))
        (List.range (marks-bitValue em+1)))
      (List.range (marks-bitValue em+1)))
      (fun entries => markedTowerContextPure (markedTowerHistogramAccumulate entries))
  else markedTowerContextPure []

theorem marked_tower_context_children_ENTIRE_simulation
    (query : MarkedTowerContextWQuery K V) (reference : MarkedTowerSourceWCachedQuery)
    (callback : ∀ size marks em depth,MarkedTowerContextRunSimulates (query size marks em depth)
      (reference size marks em depth)) (depth : Nat) (inputs : List (Nat×Bool))
    (remaining proper free : Nat) (acc : Fin depth → Nat) (weight : Int) :
    MarkedTowerContextRunSimulates
      (markedTowerContextWChildrenRec query depth inputs remaining proper free acc weight)
      (markedTowerSourceWChildrenRec reference depth inputs remaining proper free acc weight) := by
  induction inputs generalizing remaining proper free acc weight with
  | nil => exact fun _ => ⟨rfl,rfl,rfl⟩
  | cons input inputs ih =>
    simp only [markedTowerContextWChildrenRec,markedTowerSourceWChildrenRec]
    apply marked_tower_context_ENTIRE_flatMap
    intro childSize
    apply marked_tower_context_ENTIRE_flatMap
    intro childMarks
    apply marked_tower_context_ENTIRE_flatMap
    intro childEntry
    apply marked_tower_context_ENTIRE_bind _ _ _ _ (callback childSize childMarks childEntry (depth+1))
    intro sub
    apply marked_tower_context_ENTIRE_flatMap
    intro entry
    exact ih _ _ _ _ _

theorem marked_tower_context_children_dictionary_ENTIRE_simulation
    (query : MarkedTowerContextWQuery K V) (reference : MarkedTowerSourceWCachedQuery)
    (callback : ∀ size marks em depth,MarkedTowerContextRunSimulates (query size marks em depth)
      (reference size marks em depth)) (depth : Nat) (inputs : List (Nat×Bool)) (remaining proper free : Nat) :
    MarkedTowerContextRunSimulates (markedTowerContextWChildrenDictionary query depth inputs remaining proper free)
      (markedTowerSourceWChildrenDictionary reference depth inputs remaining proper free) :=
  marked_tower_context_ENTIRE_bind _ _ _ _
    (marked_tower_context_children_ENTIRE_simulation query reference callback depth inputs remaining proper free _ _)
    (fun _ => marked_tower_context_ENTIRE_pure _)

theorem marked_tower_context_W_item_ENTIRE_simulation
    (query : MarkedTowerContextWQuery K V) (reference : MarkedTowerSourceWCachedQuery)
    (callback : ∀ size marks em depth,MarkedTowerContextRunSimulates (query size marks em depth)
      (reference size marks em depth))
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat) (entry : MarkedTowerNativeMKey×Int) :
    MarkedTowerContextRunSimulates (markedTowerContextWMItem query size marks em sigma sing depth entry)
      (markedTowerSourceWMItem reference size marks em sigma sing depth entry) :=
  marked_tower_context_ENTIRE_bind _ _ _ _
    (marked_tower_context_children_dictionary_ENTIRE_simulation query reference callback depth _ _ _ _)
    (fun _ => marked_tower_context_ENTIRE_pure _)

theorem marked_tower_context_W_tmp_ENTIRE_simulation
    (query : MarkedTowerContextWQuery K V) (reference : MarkedTowerSourceWCachedQuery)
    (callback : ∀ size marks em depth,MarkedTowerContextRunSimulates (query size marks em depth)
      (reference size marks em depth)) (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerContextRunSimulates (markedTowerContextWTmp query size marks em sigma sing j depth)
      (markedTowerSourceWTmp reference size marks em sigma sing j depth) := by
  unfold markedTowerContextWTmp markedTowerSourceWTmp
  split
  · exact marked_tower_context_ENTIRE_pure _
  · apply marked_tower_context_ENTIRE_bind _ _ _ _ (marked_tower_context_M_ENTIRE_simulation _ _ _)
    intro table
    split
    · exact marked_tower_context_ENTIRE_pure _
    · apply marked_tower_context_ENTIRE_bind _ _ _ _
        (marked_tower_context_ENTIRE_flatMap _ _
          (fun entry => marked_tower_context_W_item_ENTIRE_simulation query reference callback _ _ _ _ _ _ entry) table)
      exact fun _ => marked_tower_context_ENTIRE_pure _

theorem marked_tower_context_W_group_ENTIRE_simulation
    (query : MarkedTowerContextWQuery K V) (reference : MarkedTowerSourceWCachedQuery)
    (callback : ∀ size marks em depth,MarkedTowerContextRunSimulates (query size marks em depth)
      (reference size marks em depth)) (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerContextRunSimulates (markedTowerContextWDividedGroup query size marks em sigma sing j depth)
      (markedTowerSourceWDividedGroup reference size marks em sigma sing j depth) :=
  marked_tower_context_ENTIRE_bind _ _ _ _
    (marked_tower_context_W_tmp_ENTIRE_simulation query reference callback _ _ _ _ _ _ _)
    (fun _ => marked_tower_context_ENTIRE_pure _)

theorem marked_tower_context_W_out_ENTIRE_simulation
    (query : MarkedTowerContextWQuery K V) (reference : MarkedTowerSourceWCachedQuery)
    (callback : ∀ size marks em depth,MarkedTowerContextRunSimulates (query size marks em depth)
      (reference size marks em depth)) (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerContextRunSimulates (markedTowerContextWOut query size marks em depth)
      (markedTowerSourceWOut reference size marks em depth) := by
  unfold markedTowerContextWOut markedTowerSourceWOut
  split
  · apply marked_tower_context_ENTIRE_bind _ _ _ _
    · apply marked_tower_context_ENTIRE_flatMap
      intro sigma
      apply marked_tower_context_ENTIRE_flatMap
      intro j
      apply marked_tower_context_ENTIRE_flatMap
      intro sing
      exact marked_tower_context_W_group_ENTIRE_simulation query reference callback _ _ _ _ _ _ _
    · exact fun _ => marked_tower_context_ENTIRE_pure _
  · exact marked_tower_context_ENTIRE_pure _

/-- Literal lookup/miss/assignment on the heterogeneous dictionary. Every miss
    runs the warm M schedule and all actual recursive child calls. -/
noncomputable def markedTowerContextWFuel : Nat → MarkedTowerContextWQuery K V
  | 0,size,marks,em,depth,cache => ((markedTowerContextFindW (size,marks,em,depth) cache.tt).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerContextFindW (size,marks,em,depth) cache.tt with
    | some table => (table,cache)
    | none =>
      let fresh := markedTowerContextWOut (markedTowerContextWFuel fuel) size marks em depth cache
      (fresh.1,{fresh.2 with tt:=markedTowerContextStoreW (size,marks,em,depth) fresh.1 fresh.2.tt})

theorem marked_tower_context_W_fuel_ENTIRE_simulation (fuel size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerContextRunSimulates (K:=K) (V:=V) (markedTowerContextWFuel fuel size marks em depth)
      (markedTowerSourceWFuel fuel size marks em depth) := by
  induction fuel generalizing size marks em depth with
  | zero =>
    intro cache
    exact ⟨congrArg (fun v : Option (FiniteWeightedTable (Fin depth → Nat)) => v.getD []) (marked_tower_context_ENTIRE_lookup _ cache.tt),rfl,rfl⟩
  | succ fuel ih =>
    intro cache
    have lookup := marked_tower_context_ENTIRE_lookup (size,marks,em,depth) cache.tt
    cases found : markedTowerContextFindW (size,marks,em,depth) cache.tt with
    | some table =>
      simp only [markedTowerContextWFuel,found,markedTowerSourceWFuel,markedTowerSourceContextView,←lookup]
      exact ⟨trivial,trivial,trivial⟩
    | none =>
      have body := marked_tower_context_W_out_ENTIRE_simulation (markedTowerContextWFuel fuel)
        (markedTowerSourceWFuel fuel) (fun _ _ _ _ => ih _ _ _ _) size marks em depth cache
      have assign := marked_tower_context_ENTIRE_assignment (size,marks,em,depth)
        (markedTowerContextWOut (markedTowerContextWFuel fuel) size marks em depth cache).1
        (markedTowerContextWOut (markedTowerContextWFuel fuel) size marks em depth cache).2.tt
      simp only [markedTowerContextWFuel,found,markedTowerSourceWFuel,markedTowerSourceContextView,←lookup]
      refine ⟨body.1,?_,assign.2.trans body.2.2⟩
      have levelSame := congrArg MarkedTowerSourceRootCache.levels body.2.1
      have wSame := congrArg MarkedTowerSourceRootCache.w body.2.1
      dsimp only [markedTowerSourceContextView] at levelSame wSame
      change MarkedTowerSourceRootCache.mk _ _=MarkedTowerSourceRootCache.mk _ _
      rw [assign.1,body.1,levelSame,wSame]
      rfl

noncomputable def markedTowerContextW (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerSourceContext K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerSourceContext K V :=
  markedTowerContextWFuel (size+1) size marks em depth

theorem marked_tower_context_W_ENTIRE_simulation (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerContextRunSimulates (K:=K) (V:=V) (markedTowerContextW size marks em depth)
      (markedTowerSourceW size marks em depth) :=
  marked_tower_context_W_fuel_ENTIRE_simulation (size+1) size marks em depth

/-- The actual recursive W call, with its original graph fibers, retains
    every heterogeneous foreign entry and the complete warm lower cache. -/
theorem marked_tower_context_W_ENTIRE_original_graph_census
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) (cache : MarkedTowerSourceContext K V)
    (models : MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView cache)) :
    let run := markedTowerContextW vertices.elements.length (selectionSize vertices.elements marks)
      (decide (marks entry)) (depth+1) cache
    (finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩ : Int)=
      standaloneCfgDictionaryRead run.1 hist ∧
      MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView run.2) ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerContextForeignView run.2.tt=markedTowerContextForeignView cache.tt := by
  have sim := marked_tower_context_W_ENTIRE_simulation (K:=K) (V:=V)
    vertices.elements.length (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) cache
  have original := marked_tower_source_W_ENTIRE_original_graph_census vertices entry marks depth hist
    (markedTowerSourceContextView cache) models
  exact ⟨by rw [sim.1]; exact original.1,by rw [sim.2.1]; exact original.2.1,
    by change (markedTowerSourceContextView cache).w ⊆
        (markedTowerSourceContextView (markedTowerContextW _ _ _ _ cache).2).w
       rw [sim.2.1]; exact original.2.2,sim.2.2⟩

noncomputable def markedTowerContextRawFlatRootCensus (plain proper : Nat)
    (cache : MarkedTowerSourceContext K V) : Nat×MarkedTowerSourceContext K V :=
  let run := markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource [])
    (plain+proper) proper 0 false cache.levels
  ((weightedTableObservation run.1 (fun _ => 1)).toNat,{cache with levels:=run.2})

noncomputable def markedTowerContextRecursiveRootRTraversal (parent remaining proper free : Nat) :
    FiniteWeightedTable (List Nat) → MarkedTowerSourceContext K V → Int×MarkedTowerSourceContext K V
  | [],cache => (0,cache)
  | entry::entries,cache =>
    let children := markedTowerContextWChildrenDictionary markedTowerContextW 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache
    let tail := markedTowerContextRecursiveRootRTraversal parent remaining proper free entries children.2
    (entry.2*standaloneCfgDictionaryRead children.1 (fun i => Fin.elim0 i)+tail.1,tail.2)

noncomputable def markedTowerContextLiteralRootGroup (plain proper sigma sing j : Nat)
    (cache : MarkedTowerSourceContext K V) : Int×MarkedTowerSourceContext K V :=
  if proper-sigma<j ∨ plain+proper-sigma-sing<2*j then (0,cache) else
  let root := markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels
  let updated : MarkedTowerSourceContext K V := {cache with levels:=root.2}
  if root.1=[] then (0,updated) else
  let lf := Binomial plain sing*Binomial proper sigma
  if lf=0 then (0,updated) else
  let run := markedTowerContextRecursiveRootRTraversal (plain+proper+1) (plain+proper-sigma-sing)
    (proper-sigma) (plain-sing) root.1 updated
  ((lf : Int)*run.1,run.2)

noncomputable def markedTowerContextLiteralRootGroupRun (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerSourceContext K V → Nat×MarkedTowerSourceContext K V
  | [],cache => (0,cache)
  | group::groups,cache =>
    let head := markedTowerContextLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache
    let tail := markedTowerContextLiteralRootGroupRun plain proper groups head.2
    ((head.1/(Factorial group.2.1 : Int)).toNat+tail.1,tail.2)

noncomputable def markedTowerContextLiteralRootCensus (plain proper : Nat)
    (cache : MarkedTowerSourceContext K V) : Nat×MarkedTowerSourceContext K V :=
  let flat := markedTowerContextRawFlatRootCensus plain proper cache
  let nonflat := markedTowerContextLiteralRootGroupRun plain proper
    (markedTowerSourceLiteralRootGroups plain proper) flat.2
  (flat.1+nonflat.1,nonflat.2)

theorem marked_tower_context_raw_flat_ENTIRE_simulation (plain proper : Nat) :
    MarkedTowerContextRunSimulates (K:=K) (V:=V) (markedTowerContextRawFlatRootCensus plain proper)
      (markedTowerSourceRawFlatRootCensus plain proper) := fun _ => ⟨rfl,rfl,rfl⟩

theorem marked_tower_context_root_traversal_ENTIRE_simulation (parent remaining proper free : Nat)
    (entries : FiniteWeightedTable (List Nat)) :
    MarkedTowerContextRunSimulates (K:=K) (V:=V)
      (markedTowerContextRecursiveRootRTraversal parent remaining proper free entries)
      (markedTowerSourceRecursiveRootRTraversal parent remaining proper free entries) := by
  induction entries with
  | nil => exact fun _ => ⟨rfl,rfl,rfl⟩
  | cons entry entries ih =>
    intro cache
    have children := marked_tower_context_children_dictionary_ENTIRE_simulation
      (markedTowerContextW (K:=K) (V:=V)) markedTowerSourceW
      (fun size marks em depth => marked_tower_context_W_ENTIRE_simulation size marks em depth)
      0 (entry.1.map (fun t => (t,false))) remaining proper free cache
    have tail := ih (markedTowerContextWChildrenDictionary markedTowerContextW 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache).2
    rw [children.2.1] at tail
    exact ⟨by change entry.2*standaloneCfgDictionaryRead _ _+_=_
              rw [children.1,tail.1]; rfl,tail.2.1,tail.2.2.trans children.2.2⟩

theorem marked_tower_context_root_group_ENTIRE_simulation (plain proper sigma sing j : Nat) :
    MarkedTowerContextRunSimulates (K:=K) (V:=V) (markedTowerContextLiteralRootGroup plain proper sigma sing j)
      (markedTowerSourceLiteralRootGroup plain proper sigma sing j) := by
  intro cache
  unfold markedTowerContextLiteralRootGroup markedTowerSourceLiteralRootGroup
  split
  · exact ⟨rfl,rfl,rfl⟩
  · dsimp only [markedTowerSourceContextView]
    split
    · exact ⟨rfl,rfl,rfl⟩
    · split
      · exact ⟨rfl,rfl,rfl⟩
      · have sim := marked_tower_context_root_traversal_ENTIRE_simulation
          (plain+proper+1) (plain+proper-sigma-sing) (proper-sigma) (plain-sing)
          (markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels).1
          {cache with levels:=(markedTowerSourceRCached (sing+sigma+j) sigma j cache.levels).2}
        exact ⟨congrArg (fun v : Int => ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*v)
          sim.1,sim.2⟩

theorem marked_tower_context_root_groups_ENTIRE_simulation (plain proper : Nat) (groups : List (Nat×Nat×Nat)) :
    MarkedTowerContextRunSimulates (K:=K) (V:=V) (markedTowerContextLiteralRootGroupRun plain proper groups)
      (markedTowerSourceLiteralRootGroupRun plain proper groups) := by
  induction groups with
  | nil => exact fun _ => ⟨rfl,rfl,rfl⟩
  | cons group groups ih =>
    intro cache
    have head := marked_tower_context_root_group_ENTIRE_simulation plain proper group.1 group.2.2 group.2.1 cache
    have tail := ih (markedTowerContextLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache).2
    rw [head.2.1] at tail
    exact ⟨by change (_/(Factorial group.2.1 : Int)).toNat+_=_
              rw [head.1,tail.1]; rfl,tail.2.1,tail.2.2.trans head.2.2⟩

/-- The whole raw-flat-first root loop couples EVERY intermediate warm M/W
    execution to literal heterogeneous dictionary operations. This is exact
    state equality, with no correctness assumption on opaque foreign payloads. -/
theorem marked_tower_context_root_ENTIRE_simulation (plain proper : Nat) :
    MarkedTowerContextRunSimulates (K:=K) (V:=V) (markedTowerContextLiteralRootCensus plain proper)
      (markedTowerSourceLiteralRootCensus plain proper) := by
  intro cache
  have flat := marked_tower_context_raw_flat_ENTIRE_simulation plain proper cache
  have nonflat := marked_tower_context_root_groups_ENTIRE_simulation plain proper
    (markedTowerSourceLiteralRootGroups plain proper) (markedTowerContextRawFlatRootCensus plain proper cache).2
  rw [flat.2.1] at nonflat
  exact ⟨by change (markedTowerContextRawFlatRootCensus plain proper cache).1+_=_
            rw [flat.1,nonflat.1]; rfl,nonflat.2.1,nonflat.2.2.trans flat.2.2⟩

/-- Parent assertions at the actual heterogeneous intermediate dictionaries. -/
noncomputable def MarkedTowerContextRootParentAssertions (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerSourceContext K V → Prop
  | [],_ => True
  | group::groups,cache =>
    let head := markedTowerContextLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache
    head.1%(Factorial group.2.1 : Int)=0 ∧ MarkedTowerContextRootParentAssertions plain proper groups head.2

theorem marked_tower_context_parent_assertions_ENTIRE_simulation (plain proper : Nat) (groups : List (Nat×Nat×Nat))
    (cache : MarkedTowerSourceContext K V) :
    MarkedTowerContextRootParentAssertions plain proper groups cache ↔
      MarkedTowerSourceLiteralRootParentAssertions plain proper groups (markedTowerSourceContextView cache) := by
  induction groups generalizing cache with
  | nil => rfl
  | cons group groups ih =>
    have head := marked_tower_context_root_group_ENTIRE_simulation plain proper group.1 group.2.2 group.2.1 cache
    change _%_=0 ∧ _ ↔ _%_=0 ∧ _
    rw [head.1,ih,head.2.1]

/-- Complete original graph count, modeled caches, retained W entries, EVERY
    foreign entry, and actual evolving parent assertions for the no-disk root
    port. The full ff namespace/disk/degree shortcut port is a separate gate. -/
theorem marked_tower_context_root_ENTIRE_original_execution_assertions
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerSourceContext K V)
    (models : MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView cache)) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerContextLiteralRootCensus plain proper cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView run.2) ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerContextForeignView run.2.tt=markedTowerContextForeignView cache.tt ∧
      MarkedTowerContextRootParentAssertions plain proper (markedTowerSourceLiteralRootGroups plain proper)
        (markedTowerContextRawFlatRootCensus plain proper cache).2 := by
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have sim := marked_tower_context_root_ENTIRE_simulation plain proper cache
  have original := marked_tower_source_literal_root_ENTIRE_original_execution_assertions
    vertices header marks (markedTowerSourceContextView cache) models
  refine ⟨sim.1.trans original.1,?_,?_,sim.2.2,?_⟩
  · rw [sim.2.1]; exact original.2.1
  · change (markedTowerSourceContextView cache).w ⊆
      (markedTowerSourceContextView (markedTowerContextLiteralRootCensus plain proper cache).2).w
    rw [sim.2.1]; exact original.2.2.1
  · apply (marked_tower_context_parent_assertions_ENTIRE_simulation plain proper _ _).mpr
    exact original.2.2.2

end ContextExecution
end ReducibleFlow.Formal

-- FR528: actual heterogeneous FF dictionary and separate mapped-slot LRU.

namespace ReducibleFlow.Formal
open Classical

/-- Namespace selection preserves the order of every selected dictionary row. -/
def markedTowerNamespaceView {E A : Type} (select : E → Option A) : List E → List A
  | [] => []
  | entry::rest => match select entry with
    | none => markedTowerNamespaceView select rest
    | some value => value::markedTowerNamespaceView select rest

noncomputable def markedTowerNamespaceFind {E K A : Type} (select : E → Option (K×A)) (key : K) :
    List E → Option A
  | [] => none
  | entry::rest => match select entry with
    | none => markedTowerNamespaceFind select key rest
    | some value => if value.1=key then some value.2 else markedTowerNamespaceFind select key rest

noncomputable def markedTowerNamespaceErase {E K A : Type} (select : E → Option (K×A)) (key : K) :
    List E → List E
  | [] => []
  | entry::rest => match select entry with
    | none => entry::markedTowerNamespaceErase select key rest
    | some value => if value.1=key then markedTowerNamespaceErase select key rest
        else entry::markedTowerNamespaceErase select key rest

noncomputable def markedTowerNamespaceStore {E K A : Type} (select : E → Option (K×A))
    (build : K×A → E) (key : K) (value : A) (cache : List E) : List E :=
  build (key,value)::markedTowerNamespaceErase select key cache

theorem marked_tower_namespace_ENTIRE_lookup {E K A : Type} (select : E → Option (K×A))
    (key : K) (cache : List E) :
    markedTowerNamespaceFind select key cache=markedTowerSourceMemoFind key (markedTowerNamespaceView select cache) := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    cases found : select entry with
    | none => simpa only [markedTowerNamespaceFind,markedTowerNamespaceView,found] using ih
    | some value =>
      simp only [markedTowerNamespaceFind,markedTowerNamespaceView,found,markedTowerSourceMemoFind]
      split <;> simp_all

theorem marked_tower_namespace_ENTIRE_assignment {E K A : Type} (select : E → Option (K×A))
    (build : K×A → E) (correct : ∀ value,select (build value)=some value)
    (key : K) (value : A) (cache : List E) :
    markedTowerNamespaceView select (markedTowerNamespaceStore select build key value cache)=
      markedTowerSourceMemoStore key value (markedTowerNamespaceView select cache) := by
  have erase : markedTowerNamespaceView select (markedTowerNamespaceErase select key cache)=
      (markedTowerNamespaceView select cache).filter (fun entry => decide (entry.1≠key)) := by
    induction cache with
    | nil => rfl
    | cons entry rest ih =>
      cases found : select entry with
      | none => simpa only [markedTowerNamespaceErase,markedTowerNamespaceView,found] using ih
      | some pair =>
        by_cases same : pair.1=key
        · simpa only [markedTowerNamespaceErase,markedTowerNamespaceView,found,ite_eq_left same,
            same,ite_true,ne_eq,not_true_eq_false,decide_false,List.filter_cons_of_neg,Bool.false_eq_true,not_false_eq_true] using ih
        · simpa only [markedTowerNamespaceErase,markedTowerNamespaceView,found,ite_eq_right same,
            same,ite_false,ne_eq,not_false_eq_true,decide_true,List.filter_cons_of_pos] using congrArg (List.cons pair) ih
  simpa only [markedTowerNamespaceStore,markedTowerNamespaceView,correct,markedTowerSourceMemoStore]
    using congrArg (List.cons (key,value)) erase

theorem marked_tower_namespace_ENTIRE_other_assignment {E K A B : Type}
    (select : E → Option (K×A)) (build : K×A → E) (observe : E → Option B)
    (disjoint : ∀ entry,select entry≠none → observe entry=none)
    (outside : ∀ value,observe (build value)=none) (key : K) (value : A) (cache : List E) :
    markedTowerNamespaceView observe (markedTowerNamespaceStore select build key value cache)=
      markedTowerNamespaceView observe cache := by
  have erase : markedTowerNamespaceView observe (markedTowerNamespaceErase select key cache)=
      markedTowerNamespaceView observe cache := by
    induction cache with
    | nil => rfl
    | cons entry rest ih =>
      cases found : select entry with
      | none =>
        simp only [markedTowerNamespaceErase,found,markedTowerNamespaceView]
        cases observe entry <;> simp_all
      | some pair =>
        have absent := disjoint entry (by rw [found]; exact Option.some_ne_none _)
        simp only [markedTowerNamespaceErase,found]
        split <;> simp only [markedTowerNamespaceView,absent,ih]
  simpa only [markedTowerNamespaceStore,markedTowerNamespaceView,outside] using erase

/-- The four disjoint namespaces of the shared _ff_state used by this port.
    Foreign keys can include every scalar/tuple key, including refined dptree
    keys; the dp constructor denotes flags refined=stat_refined=false. -/
inductive MarkedTowerFFEntry (K V : Type) where
  | level : MarkedTowerLevelRawCacheKey → FiniteWeightedTable MarkedTowerLevelLiteralParentKey → MarkedTowerFFEntry K V
  | assembly : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey) → MarkedTowerFFEntry K V
  | dp : MarkedTowerAssemblyCacheKey → FiniteWeightedTable MarkedTowerAssemblyRawKey → MarkedTowerFFEntry K V
  | foreign : K → V → MarkedTowerFFEntry K V

def markedTowerFFLevelSelect {K V : Type} : MarkedTowerFFEntry K V →
    Option (MarkedTowerLevelRawCacheKey×FiniteWeightedTable MarkedTowerLevelLiteralParentKey)
  | .level key table => some (key,table) | _ => none

def markedTowerFFAssemblySelect {K V : Type} : MarkedTowerFFEntry K V →
    Option (Unit×List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
  | .assembly tables => some ((),tables) | _ => none

def markedTowerFFDPSelect {K V : Type} : MarkedTowerFFEntry K V →
    Option (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey)
  | .dp key table => some (key,table) | _ => none

def markedTowerFFForeignSelect {K V : Type} : MarkedTowerFFEntry K V → Option (K×V)
  | .foreign key value => some (key,value) | _ => none

structure MarkedTowerFFContext (K V : Type) where
  dictionary : List (MarkedTowerFFEntry K V)
  mapped : List (LevelSlotSignature×FiniteWeightedTable MarkedTowerLevelMappedSlotKey)

noncomputable def markedTowerFFContextView {K V : Type} (cache : MarkedTowerFFContext K V) :
    MarkedTowerLevelSourceCache :=
  ⟨markedTowerNamespaceView markedTowerFFLevelSelect cache.dictionary,cache.mapped,
    ⟨markedTowerNamespaceFind markedTowerFFAssemblySelect () cache.dictionary,
      markedTowerNamespaceView markedTowerFFDPSelect cache.dictionary⟩⟩

def markedTowerFFForeignView {K V : Type} (cache : MarkedTowerFFContext K V) :=
  markedTowerNamespaceView markedTowerFFForeignSelect cache.dictionary

section FFExecution
variable {K V : Type}

noncomputable def markedTowerFFStoreLevel (key : MarkedTowerLevelRawCacheKey)
    (table : FiniteWeightedTable MarkedTowerLevelLiteralParentKey) (cache : MarkedTowerFFContext K V) :=
  {cache with dictionary:=(markedTowerNamespaceStore markedTowerFFLevelSelect
    (fun pair => .level pair.1 pair.2) key table cache.dictionary)}

noncomputable def markedTowerFFStoreAssembly
    (tables : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (cache : MarkedTowerFFContext K V) :=
  {cache with dictionary:=(markedTowerNamespaceStore markedTowerFFAssemblySelect
    (fun pair => .assembly pair.2) () tables cache.dictionary)}

noncomputable def markedTowerFFStoreDP (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerAssemblyRawKey) (cache : MarkedTowerFFContext K V) :=
  {cache with dictionary:=(markedTowerNamespaceStore markedTowerFFDPSelect
    (fun pair => .dp pair.1 pair.2) key table cache.dictionary)}

theorem marked_tower_FF_level_ENTIRE_assignment (key : MarkedTowerLevelRawCacheKey) (table : FiniteWeightedTable MarkedTowerLevelLiteralParentKey)
    (cache : MarkedTowerFFContext K V) :
    markedTowerFFContextView (markedTowerFFStoreLevel key table cache)={markedTowerFFContextView cache with levels:=markedTowerSourceMemoStore key table (markedTowerFFContextView cache).levels} ∧
      markedTowerFFForeignView (markedTowerFFStoreLevel key table cache)=markedTowerFFForeignView cache := by
  have levelView := marked_tower_namespace_ENTIRE_assignment (K:=MarkedTowerLevelRawCacheKey)
    (markedTowerFFLevelSelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.level pair.1 pair.2) (by intro value; cases value; rfl) key table cache.dictionary
  have assemblyView := marked_tower_namespace_ENTIRE_other_assignment
    (markedTowerFFLevelSelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.level pair.1 pair.2) markedTowerFFAssemblySelect
    (by intro entry; cases entry <;> simp_all [markedTowerFFLevelSelect,markedTowerFFAssemblySelect])
    (by intro value; rfl) key table cache.dictionary
  have dpView := marked_tower_namespace_ENTIRE_other_assignment
    (markedTowerFFLevelSelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.level pair.1 pair.2) markedTowerFFDPSelect
    (by intro entry; cases entry <;> simp_all [markedTowerFFLevelSelect,markedTowerFFDPSelect])
    (by intro value; rfl) key table cache.dictionary
  have foreignView := marked_tower_namespace_ENTIRE_other_assignment
    (markedTowerFFLevelSelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.level pair.1 pair.2) markedTowerFFForeignSelect
    (by intro entry; cases entry <;> simp_all [markedTowerFFLevelSelect,markedTowerFFForeignSelect])
    (by intro value; rfl) key table cache.dictionary
  have assemblyFind := congrArg (markedTowerSourceMemoFind ()) assemblyView
  simp only [←marked_tower_namespace_ENTIRE_lookup] at assemblyFind
  constructor
  · dsimp only [markedTowerFFStoreLevel,markedTowerFFContextView]
    rw [levelView,assemblyFind,dpView]
  · exact foreignView

theorem marked_tower_FF_assembly_ENTIRE_assignment (tables : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (cache : MarkedTowerFFContext K V) :
    markedTowerFFContextView (markedTowerFFStoreAssembly tables cache)={markedTowerFFContextView cache with assembly:={(markedTowerFFContextView cache).assembly with asm:=some tables}} ∧
      markedTowerFFForeignView (markedTowerFFStoreAssembly tables cache)=markedTowerFFForeignView cache := by
  have levelView := marked_tower_namespace_ENTIRE_other_assignment
    (markedTowerFFAssemblySelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.assembly pair.2) markedTowerFFLevelSelect
    (by intro entry; cases entry <;> simp_all [markedTowerFFAssemblySelect,markedTowerFFLevelSelect])
    (by intro value; rfl) () tables cache.dictionary
  have assemblyView := marked_tower_namespace_ENTIRE_assignment (K:=Unit)
    (markedTowerFFAssemblySelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.assembly pair.2) (by intro value; cases value; rfl) () tables cache.dictionary
  have dpView := marked_tower_namespace_ENTIRE_other_assignment
    (markedTowerFFAssemblySelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.assembly pair.2) markedTowerFFDPSelect
    (by intro entry; cases entry <;> simp_all [markedTowerFFAssemblySelect,markedTowerFFDPSelect])
    (by intro value; rfl) () tables cache.dictionary
  have foreignView := marked_tower_namespace_ENTIRE_other_assignment
    (markedTowerFFAssemblySelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.assembly pair.2) markedTowerFFForeignSelect
    (by intro entry; cases entry <;> simp_all [markedTowerFFAssemblySelect,markedTowerFFForeignSelect])
    (by intro value; rfl) () tables cache.dictionary
  have assemblyFind := congrArg (markedTowerSourceMemoFind ()) assemblyView
  rw [marked_tower_source_memo_ENTIRE_stored_find] at assemblyFind
  simp only [←marked_tower_namespace_ENTIRE_lookup] at assemblyFind
  constructor
  · dsimp only [markedTowerFFStoreAssembly,markedTowerFFContextView]
    rw [levelView,assemblyFind,dpView]
  · exact foreignView

theorem marked_tower_FF_dp_ENTIRE_assignment (key : MarkedTowerAssemblyCacheKey) (table : FiniteWeightedTable MarkedTowerAssemblyRawKey)
    (cache : MarkedTowerFFContext K V) :
    markedTowerFFContextView (markedTowerFFStoreDP key table cache)={markedTowerFFContextView cache with assembly:={(markedTowerFFContextView cache).assembly with dptree:=markedTowerSourceMemoStore key table (markedTowerFFContextView cache).assembly.dptree}} ∧
      markedTowerFFForeignView (markedTowerFFStoreDP key table cache)=markedTowerFFForeignView cache := by
  have levelView := marked_tower_namespace_ENTIRE_other_assignment
    (markedTowerFFDPSelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.dp pair.1 pair.2) markedTowerFFLevelSelect
    (by intro entry; cases entry <;> simp_all [markedTowerFFDPSelect,markedTowerFFLevelSelect])
    (by intro value; rfl) key table cache.dictionary
  have assemblyView := marked_tower_namespace_ENTIRE_other_assignment
    (markedTowerFFDPSelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.dp pair.1 pair.2) markedTowerFFAssemblySelect
    (by intro entry; cases entry <;> simp_all [markedTowerFFDPSelect,markedTowerFFAssemblySelect])
    (by intro value; rfl) key table cache.dictionary
  have dpView := marked_tower_namespace_ENTIRE_assignment (K:=MarkedTowerAssemblyCacheKey)
    (markedTowerFFDPSelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.dp pair.1 pair.2) (by intro value; cases value; rfl) key table cache.dictionary
  have foreignView := marked_tower_namespace_ENTIRE_other_assignment
    (markedTowerFFDPSelect (K:=K) (V:=V)) (fun pair => MarkedTowerFFEntry.dp pair.1 pair.2) markedTowerFFForeignSelect
    (by intro entry; cases entry <;> simp_all [markedTowerFFDPSelect,markedTowerFFForeignSelect])
    (by intro value; rfl) key table cache.dictionary
  have assemblyFind := congrArg (markedTowerSourceMemoFind ()) assemblyView
  simp only [←marked_tower_namespace_ENTIRE_lookup] at assemblyFind
  constructor
  · dsimp only [markedTowerFFStoreDP,markedTowerFFContextView]
    rw [levelView,assemblyFind,dpView]
  · exact foreignView

/-- Exact simulation includes the separate LRU, every active dictionary slice
    and the untouched arbitrary foreign keys. -/
def MarkedTowerFFRunSimulates {A : Type}
    (actual : MarkedTowerFFContext K V → A×MarkedTowerFFContext K V)
    (reference : MarkedTowerLevelSourceCache → A×MarkedTowerLevelSourceCache) : Prop :=
  ∀ cache,(actual cache).1=(reference (markedTowerFFContextView cache)).1 ∧
    markedTowerFFContextView (actual cache).2=(reference (markedTowerFFContextView cache)).2 ∧
    markedTowerFFForeignView (actual cache).2=markedTowerFFForeignView cache

def markedTowerFFLiftAssembly {A : Type} (run : MarkedTowerAssemblyCache → A×MarkedTowerAssemblyCache)
    (cache : MarkedTowerLevelSourceCache) :=
  let result := run cache.assembly
  (result.1,{cache with assembly:=result.2})

noncomputable def markedTowerFFInitializeAssembly
    (loaded : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (cache : MarkedTowerFFContext K V) : MarkedTowerFFContext K V :=
  match markedTowerNamespaceFind markedTowerFFAssemblySelect () cache.dictionary with
  | none => markedTowerFFStoreAssembly loaded cache
  | some _ => cache

theorem marked_tower_FF_initialize_ENTIRE_view
    (loaded : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (cache : MarkedTowerFFContext K V) :
    markedTowerFFContextView (markedTowerFFInitializeAssembly loaded cache)=
      {markedTowerFFContextView cache with assembly:={(markedTowerFFContextView cache).assembly with
        asm:=some ((markedTowerFFContextView cache).assembly.asm.getD loaded)}} ∧
      markedTowerFFForeignView (markedTowerFFInitializeAssembly loaded cache)=markedTowerFFForeignView cache := by
  cases found : markedTowerNamespaceFind markedTowerFFAssemblySelect () cache.dictionary with
  | none =>
    simpa only [markedTowerFFInitializeAssembly,found,markedTowerFFContextView,Option.getD_none]
      using marked_tower_FF_assembly_ENTIRE_assignment loaded cache
  | some entries =>
    simp only [markedTowerFFInitializeAssembly,found,markedTowerFFContextView,Option.getD_some]
    exact ⟨trivial,trivial⟩

noncomputable def markedTowerFFDPCached (key : MarkedTowerAssemblyCacheKey)
    (cache : MarkedTowerFFContext K V) : FiniteWeightedTable MarkedTowerAssemblyRawKey×MarkedTowerFFContext K V :=
  match markedTowerNamespaceFind markedTowerFFDPSelect key cache.dictionary with
  | some table => (table,cache)
  | none =>
    let table := markedTowerAssemblyDPPackedTable key.1 key.2.1 key.2.2.1 key.2.2.2
    (table,markedTowerFFStoreDP key table cache)

theorem marked_tower_FF_DP_ENTIRE_simulation (key : MarkedTowerAssemblyCacheKey) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFDPCached key)
      (markedTowerFFLiftAssembly (markedTowerAssemblyDPCached key)) := by
  intro cache
  have lookup := marked_tower_namespace_ENTIRE_lookup markedTowerFFDPSelect key cache.dictionary
  cases found : markedTowerNamespaceFind markedTowerFFDPSelect key cache.dictionary with
  | some table =>
    simp only [markedTowerFFDPCached,markedTowerFFLiftAssembly,markedTowerAssemblyDPCached,
      markedTowerFFContextView,←lookup,found]
    exact ⟨trivial,trivial,trivial⟩
  | none =>
    have store := marked_tower_FF_dp_ENTIRE_assignment key
      (markedTowerAssemblyDPPackedTable key.1 key.2.1 key.2.2.1 key.2.2.2) cache
    simp only [markedTowerFFDPCached,markedTowerFFLiftAssembly,markedTowerAssemblyDPCached,
      markedTowerFFContextView,←lookup,found]
    exact ⟨trivial,store⟩

/-- Actual asm initialization, nested lookup, DP miss and filtered nested
    assignment all execute on the SAME heterogeneous dictionary. -/
noncomputable def markedTowerFFRawAssemblyCached
    (loaded : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerFFContext K V) :
    FiniteWeightedTable MarkedTowerAssemblyRawKey×MarkedTowerFFContext K V :=
  let entries := (markedTowerNamespaceFind markedTowerFFAssemblySelect () cache.dictionary).getD loaded
  let initialized := markedTowerFFInitializeAssembly loaded cache
  match markedTowerSourceMemoFind key entries with
  | some table => (table,initialized)
  | none =>
    let run := markedTowerFFDPCached key initialized
    let table := weightedTableRemoveZeros run.1
    (table,markedTowerFFStoreAssembly (markedTowerSourceMemoStore key table entries) run.2)

theorem marked_tower_FF_raw_assembly_ENTIRE_simulation
    (loaded : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFRawAssemblyCached loaded key)
      (markedTowerFFLiftAssembly (markedTowerAssemblyRawCached loaded key)) := by
  intro cache
  let entries := (markedTowerFFContextView cache).assembly.asm.getD loaded
  let initialized := markedTowerFFInitializeAssembly loaded cache
  have init := marked_tower_FF_initialize_ENTIRE_view loaded cache
  have actualEntries : (markedTowerNamespaceFind markedTowerFFAssemblySelect () cache.dictionary).getD loaded=entries := rfl
  have referenceEntries : (markedTowerFFContextView cache).assembly.asm.getD loaded=entries := rfl
  cases found : markedTowerSourceMemoFind key entries with
  | some table =>
    simp only [markedTowerFFRawAssemblyCached,markedTowerFFLiftAssembly,markedTowerAssemblyRawCached,
      actualEntries,referenceEntries,found]
    exact ⟨trivial,init⟩
  | none =>
    have dp := marked_tower_FF_DP_ENTIRE_simulation key initialized
    have store := marked_tower_FF_assembly_ENTIRE_assignment
      (markedTowerSourceMemoStore key (weightedTableRemoveZeros (markedTowerFFDPCached key initialized).1) entries)
      (markedTowerFFDPCached key initialized).2
    rw [init.1] at dp
    simp only [markedTowerFFRawAssemblyCached,markedTowerFFLiftAssembly,markedTowerAssemblyRawCached,
      actualEntries,referenceEntries,found]
    refine ⟨?_,?_,store.2.trans (dp.2.2.trans init.2)⟩
    · change weightedTableRemoveZeros (markedTowerFFDPCached key initialized).1=_
      rw [dp.1]
      rfl
    · change markedTowerFFContextView (markedTowerFFStoreAssembly _ _)=_
      rw [store.1,dp.2.1,dp.1]
      rfl

noncomputable def markedTowerFFAssemblyCached
    (loaded : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool) (cache : MarkedTowerFFContext K V) :=
  let run := markedTowerFFRawAssemblyCached loaded (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present) cache
  (markedTowerAssemblyPostFilter (markedTowerLevelLiteralMaskPair rows).2 present run.1,run.2)

theorem marked_tower_FF_assembly_ENTIRE_simulation
    (loaded : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFAssemblyCached loaded rows size present)
      (markedTowerLevelRawAssemblyQuery (markedTowerAssemblyCachedSource loaded) rows size present) := by
  intro cache
  have sim := marked_tower_FF_raw_assembly_ENTIRE_simulation loaded
    (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present) cache
  exact ⟨congrArg (markedTowerAssemblyPostFilter (markedTowerLevelLiteralMaskPair rows).2 present) sim.1,sim.2⟩

/-- Each sibling starts from the preceding actual heterogeneous state. -/
theorem marked_tower_FF_flatMap_ENTIRE_simulation {A B : Type}
    (actual : A → MarkedTowerFFContext K V → List B×MarkedTowerFFContext K V)
    (reference : A → MarkedTowerLevelSourceCache → List B×MarkedTowerLevelSourceCache)
    (simulates : ∀ a,MarkedTowerFFRunSimulates (actual a) (reference a))
    (xs : List A) :
    MarkedTowerFFRunSimulates (markedTowerLevelStateFlatMap actual xs)
      (markedTowerLevelStateFlatMap reference xs) := by
  intro cache
  induction xs generalizing cache with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a rest ih =>
    have first := simulates a cache
    have later := ih (actual a cache).2
    rw [first.2.1] at later
    exact ⟨by change (actual a cache).1++_=_; rw [first.1,later.1]; rfl,
      later.2.1,later.2.2.trans first.2.2⟩

/-- Callback simulation retains the literal DFS order and empty-slot pruning. -/
theorem marked_tower_FF_DFS_ENTIRE_simulation
    (actualSlot : LevelSlotSignature → MarkedTowerFFContext K V →
      FiniteWeightedTable MarkedTowerLevelMappedSlotKey×MarkedTowerFFContext K V)
    (referenceSlot : LevelSlotSignature → MarkedTowerLevelSourceCache →
      FiniteWeightedTable MarkedTowerLevelMappedSlotKey×MarkedTowerLevelSourceCache)
    (actualAssembly : List LevelSlotSignature → Nat → Bool → MarkedTowerFFContext K V →
      FiniteWeightedTable (Nat×Nat×Bool)×MarkedTowerFFContext K V)
    (referenceAssembly : List LevelSlotSignature → Nat → Bool → MarkedTowerLevelSourceCache →
      FiniteWeightedTable (Nat×Nat×Bool)×MarkedTowerLevelSourceCache)
    (slotSimulates : ∀ signature,MarkedTowerFFRunSimulates (actualSlot signature) (referenceSlot signature))
    (assemblySimulates : ∀ rows size present,
      MarkedTowerFFRunSimulates (actualAssembly rows size present) (referenceAssembly rows size present))
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (rows : List LevelSlotSignature) (slots : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey)) :
    MarkedTowerFFRunSimulates
      (markedTowerLevelCachedDFS actualSlot actualAssembly left size mu chi phi present previous rows slots)
      (markedTowerLevelCachedDFS referenceSlot referenceAssembly left size mu chi phi present previous rows slots) := by
  induction left generalizing size mu chi phi present previous rows slots with
  | zero =>
    intro cache
    simp only [markedTowerLevelCachedDFS]
    split
    · have sim := assemblySimulates rows size present cache
      exact ⟨congrArg (fun table => [(rows,markedTowerLevelExecutedLeafTable slots table present)]) sim.1,sim.2⟩
    · exact ⟨rfl,rfl,rfl⟩
  | succ left ih =>
    apply marked_tower_FF_flatMap_ENTIRE_simulation
    intro signature cache
    have sim := slotSimulates signature cache
    by_cases empty : (referenceSlot signature (markedTowerFFContextView cache)).1=[]
    · simp only [sim.1,empty,ite_true]
      exact ⟨trivial,sim.2⟩
    · simp only [sim.1,empty,ite_false]
      have later := ih (size-signature.size) (mu-signature.markCount)
        (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
        (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
        (rows++[signature]) (slots++[(referenceSlot signature (markedTowerFFContextView cache)).1])
        (actualSlot signature cache).2
      rw [sim.2.1] at later
      exact ⟨later.1,later.2.1,later.2.2.trans sim.2.2⟩

section NumericSimulation
variable
    (actualSlot : LevelSlotSignature → MarkedTowerFFContext K V →
      FiniteWeightedTable MarkedTowerLevelMappedSlotKey×MarkedTowerFFContext K V)
    (referenceSlot : LevelSlotSignature → MarkedTowerLevelSourceCache →
      FiniteWeightedTable MarkedTowerLevelMappedSlotKey×MarkedTowerLevelSourceCache)
    (actualAssembly : List LevelSlotSignature → Nat → Bool → MarkedTowerFFContext K V →
      FiniteWeightedTable (Nat×Nat×Bool)×MarkedTowerFFContext K V)
    (referenceAssembly : List LevelSlotSignature → Nat → Bool → MarkedTowerLevelSourceCache →
      FiniteWeightedTable (Nat×Nat×Bool)×MarkedTowerLevelSourceCache)
    (slotSimulates : ∀ signature,MarkedTowerFFRunSimulates (actualSlot signature) (referenceSlot signature))
    (assemblySimulates : ∀ rows size present,
      MarkedTowerFFRunSimulates (actualAssembly rows size present) (referenceAssembly rows size present))

include slotSimulates assemblySimulates
theorem marked_tower_FF_stratum_ENTIRE_simulation (size mu chi : Nat) (present : Bool) (c : Nat) :
    MarkedTowerFFRunSimulates
      (markedTowerLevelNumericRawStratum actualSlot actualAssembly size mu chi present c)
      (markedTowerLevelNumericRawStratum referenceSlot referenceAssembly size mu chi present c) := by
  intro cache
  have run := marked_tower_FF_DFS_ENTIRE_simulation actualSlot referenceSlot actualAssembly referenceAssembly
    slotSimulates assemblySimulates c size mu chi (size-mu-chi-bitValue present) present none [] [] cache
  dsimp only [markedTowerLevelNumericRawStratum]
  refine ⟨?_,run.2⟩
  rw [run.1]

theorem marked_tower_FF_miss_ENTIRE_simulation (size mu chi : Nat) (present : Bool) :
    MarkedTowerFFRunSimulates
      (markedTowerLevelNumericRawMiss actualSlot actualAssembly size mu chi present)
      (markedTowerLevelNumericRawMiss referenceSlot referenceAssembly size mu chi present) := by
  intro cache
  simp only [markedTowerLevelNumericRawMiss]
  split
  · have run := marked_tower_FF_flatMap_ENTIRE_simulation
      (fun c : Fin (size+1) => markedTowerLevelNumericRawStratum actualSlot actualAssembly size mu chi present c.val)
      (fun c : Fin (size+1) => markedTowerLevelNumericRawStratum referenceSlot referenceAssembly size mu chi present c.val)
      (fun c => marked_tower_FF_stratum_ENTIRE_simulation actualSlot referenceSlot actualAssembly referenceAssembly
        slotSimulates assemblySimulates size mu chi present c.val) (finListing (size+1)).elements cache
    exact ⟨congrArg weightedTableCompact run.1,run.2⟩
  · exact ⟨rfl,rfl,rfl⟩
end NumericSimulation

/-- The @lru_cache mapped-slot dictionary is separate from _ff_state. -/
noncomputable def markedTowerFFMappedCached
    (childQuery : Nat → Nat → Nat → Bool → MarkedTowerFFContext K V →
      FiniteWeightedTable MarkedTowerLevelLiteralParentKey×MarkedTowerFFContext K V)
    (signature : LevelSlotSignature) (cache : MarkedTowerFFContext K V) :
    FiniteWeightedTable MarkedTowerLevelMappedSlotKey×MarkedTowerFFContext K V :=
  match markedTowerSourceMemoFind signature cache.mapped with
  | some table => (table,cache)
  | none =>
    let run := markedTowerLevelRawMappedQuery childQuery signature cache
    (run.1,{run.2 with mapped:=markedTowerSourceMemoStore signature run.1 run.2.mapped})

theorem marked_tower_FF_mapped_ENTIRE_simulation
    (actualChild : Nat → Nat → Nat → Bool → MarkedTowerFFContext K V →
      FiniteWeightedTable MarkedTowerLevelLiteralParentKey×MarkedTowerFFContext K V)
    (referenceChild : MarkedTowerLevelRawCachedQuery MarkedTowerAssemblyCache)
    (childSimulates : ∀ size mu chi present,
      MarkedTowerFFRunSimulates (actualChild size mu chi present) (referenceChild size mu chi present))
    (signature : LevelSlotSignature) :
    MarkedTowerFFRunSimulates (markedTowerFFMappedCached actualChild signature)
      (markedTowerLevelRawMappedCached referenceChild signature) := by
  intro cache
  have mappedView : (markedTowerFFContextView cache).mapped=cache.mapped := rfl
  cases found : markedTowerSourceMemoFind signature cache.mapped with
  | some table =>
    simp only [markedTowerFFMappedCached,markedTowerLevelRawMappedCached,mappedView,found]
    exact ⟨trivial,trivial,trivial⟩
  | none =>
    have child := childSimulates (signature.size-1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache
    have run : (markedTowerLevelRawMappedQuery actualChild signature cache).1=
        (markedTowerLevelRawMappedQuery referenceChild signature (markedTowerFFContextView cache)).1 ∧
        markedTowerFFContextView (markedTowerLevelRawMappedQuery actualChild signature cache).2=
          (markedTowerLevelRawMappedQuery referenceChild signature (markedTowerFFContextView cache)).2 ∧
        markedTowerFFForeignView (markedTowerLevelRawMappedQuery actualChild signature cache).2=markedTowerFFForeignView cache :=
      ⟨congrArg (markedTowerLevelRawMappedRun (levelSlotRootChildFlag signature.rootColor)) child.1,child.2⟩
    simp only [markedTowerFFMappedCached,markedTowerLevelRawMappedCached,mappedView,found]
    refine ⟨run.1,?_,run.2.2⟩
    change {markedTowerFFContextView (markedTowerLevelRawMappedQuery actualChild signature cache).2 with
      mapped:=markedTowerSourceMemoStore signature (markedTowerLevelRawMappedQuery actualChild signature cache).1
        (markedTowerFFContextView (markedTowerLevelRawMappedQuery actualChild signature cache).2).mapped}=_
    rw [run.1,run.2.1]

/-- Literal lvl scan/store, with asm and plain dptree in the SAME dictionary. -/
noncomputable def markedTowerFFRawFuel
    (loaded : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey)) :
    Nat → Nat → Nat → Nat → Bool → MarkedTowerFFContext K V →
      FiniteWeightedTable MarkedTowerLevelLiteralParentKey×MarkedTowerFFContext K V
  | 0,size,mu,chi,present,cache =>
    ((markedTowerNamespaceFind markedTowerFFLevelSelect (size,mu,chi,present) cache.dictionary).getD [],cache)
  | fuel+1,size,mu,chi,present,cache =>
    match markedTowerNamespaceFind markedTowerFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some table => (table,cache)
    | none =>
      let run := markedTowerLevelNumericRawMiss
        (markedTowerFFMappedCached (markedTowerFFRawFuel loaded fuel))
        (markedTowerFFAssemblyCached loaded) size mu chi present cache
      (run.1,markedTowerFFStoreLevel (size,mu,chi,present) run.1 run.2)

/-- Exact state and output coupling holds at EVERY fuel, before size adequacy
    or cache correctness is used; no cache projection is used to execute a miss. -/
theorem marked_tower_FF_raw_fuel_ENTIRE_simulation
    (loaded : List (MarkedTowerAssemblyCacheKey×FiniteWeightedTable MarkedTowerAssemblyRawKey))
    (fuel size mu chi : Nat) (present : Bool) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFRawFuel loaded fuel size mu chi present)
      (markedTowerLevelRawCachedFuel (markedTowerAssemblyCachedSource loaded) fuel size mu chi present) := by
  induction fuel generalizing size mu chi present with
  | zero =>
    intro cache
    have lookup : markedTowerSourceMemoFind (size,mu,chi,present) (markedTowerFFContextView cache).levels=
        markedTowerNamespaceFind markedTowerFFLevelSelect (size,mu,chi,present) cache.dictionary :=
      (marked_tower_namespace_ENTIRE_lookup _ _ _).symm
    simp only [markedTowerFFRawFuel,markedTowerLevelRawCachedFuel,lookup]
    exact ⟨trivial,trivial,trivial⟩
  | succ fuel ih =>
    intro cache
    have lookup : markedTowerSourceMemoFind (size,mu,chi,present) (markedTowerFFContextView cache).levels=
        markedTowerNamespaceFind markedTowerFFLevelSelect (size,mu,chi,present) cache.dictionary :=
      (marked_tower_namespace_ENTIRE_lookup _ _ _).symm
    cases found : markedTowerNamespaceFind markedTowerFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some table =>
      simp only [markedTowerFFRawFuel,markedTowerLevelRawCachedFuel,lookup,found]
      exact ⟨trivial,trivial,trivial⟩
    | none =>
      have run := marked_tower_FF_miss_ENTIRE_simulation
        (markedTowerFFMappedCached (markedTowerFFRawFuel loaded fuel))
        (markedTowerLevelRawMappedCached (markedTowerLevelRawCachedFuel (markedTowerAssemblyCachedSource loaded) fuel))
        (markedTowerFFAssemblyCached loaded) (markedTowerLevelRawAssemblyQuery (markedTowerAssemblyCachedSource loaded))
        (marked_tower_FF_mapped_ENTIRE_simulation _ _ ih)
        (marked_tower_FF_assembly_ENTIRE_simulation loaded) size mu chi present cache
      have store := marked_tower_FF_level_ENTIRE_assignment (size,mu,chi,present)
        (markedTowerLevelNumericRawMiss (markedTowerFFMappedCached (markedTowerFFRawFuel loaded fuel))
          (markedTowerFFAssemblyCached loaded) size mu chi present cache).1
        (markedTowerLevelNumericRawMiss (markedTowerFFMappedCached (markedTowerFFRawFuel loaded fuel))
          (markedTowerFFAssemblyCached loaded) size mu chi present cache).2
      simp only [markedTowerFFRawFuel,markedTowerLevelRawCachedFuel,lookup,found]
      refine ⟨run.1,?_,store.2.trans run.2.2⟩
      rw [store.1,run.1,run.2.1]

noncomputable def markedTowerFFRawSource (size mu chi : Nat) (present : Bool) :
    MarkedTowerFFContext K V → FiniteWeightedTable MarkedTowerLevelLiteralParentKey×MarkedTowerFFContext K V :=
  markedTowerFFRawFuel [] (size+1) size mu chi present

theorem marked_tower_FF_raw_ENTIRE_simulation (size mu chi : Nat) (present : Bool) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFRawSource size mu chi present)
      (markedTowerLevelRawCachedSource (markedTowerAssemblyCachedSource []) size mu chi present) :=
  marked_tower_FF_raw_fuel_ENTIRE_simulation [] (size+1) size mu chi present

def MarkedTowerFFCacheModels (cache : MarkedTowerFFContext K V) : Prop :=
  MarkedTowerLevelSourceCacheModels (markedTowerFFContextView cache)

/-- The complete literal dictionary, not a finite prefix, has the genuine
    reduced graph census under the frozen absent-assembly-file loader. -/
theorem marked_tower_FF_raw_ENTIRE_dictionary (size mu chi : Nat) (present : Bool)
    (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) :
    MarkedTowerLevelRawTableCorrect (size,mu,chi,present) (markedTowerFFRawSource size mu chi present cache).1 ∧
      MarkedTowerFFCacheModels (markedTowerFFRawSource size mu chi present cache).2 ∧
      markedTowerFFForeignView (markedTowerFFRawSource size mu chi present cache).2=markedTowerFFForeignView cache := by
  have sim := marked_tower_FF_raw_ENTIRE_simulation size mu chi present cache
  have run := marked_tower_level_assembly_cached_ENTIRE_warm_dictionary size mu chi present
    (markedTowerFFContextView cache) models
  exact ⟨by rw [sim.1]; exact run.1,by change MarkedTowerLevelSourceCacheModels _; rw [sim.2.1]; exact run.2,sim.2.2⟩

noncomputable def markedTowerFFRCached (size mu chi : Nat) (cache : MarkedTowerFFContext K V) :=
  let run := markedTowerFFRawSource size mu chi false cache
  (markedTowerSourceRExpand (markedTowerSourceRAccumulator run.1),run.2)

noncomputable def markedTowerFFMCached (size mu chi : Nat) (cache : MarkedTowerFFContext K V) :=
  let run := markedTowerFFRawSource size mu chi true cache
  (markedTowerSourceMExpand (markedTowerSourceMAccumulator run.1),run.2)

noncomputable def markedTowerFFMFullCached (size mu chi : Nat) (cache : MarkedTowerFFContext K V) :=
  let run := markedTowerFFMCached size mu chi cache
  (weightedTableCoalesce (weightedTablePushforward markedTowerSourceMFullKey run.1),run.2)

theorem marked_tower_FF_R_ENTIRE_simulation (size mu chi : Nat) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFRCached size mu chi) (markedTowerSourceRCached size mu chi) := by
  intro cache
  have raw := marked_tower_FF_raw_ENTIRE_simulation size mu chi false cache
  exact ⟨congrArg (fun table => markedTowerSourceRExpand (markedTowerSourceRAccumulator table)) raw.1,raw.2⟩

theorem marked_tower_FF_M_ENTIRE_simulation (size mu chi : Nat) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFMCached size mu chi) (markedTowerSourceMCached size mu chi) := by
  intro cache
  have raw := marked_tower_FF_raw_ENTIRE_simulation size mu chi true cache
  exact ⟨congrArg (fun table => markedTowerSourceMExpand (markedTowerSourceMAccumulator table)) raw.1,raw.2⟩

theorem marked_tower_FF_M_full_ENTIRE_simulation (size mu chi : Nat) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFMFullCached size mu chi) (markedTowerSourceMFullCached size mu chi) := by
  intro cache
  have reduced := marked_tower_FF_M_ENTIRE_simulation size mu chi cache
  exact ⟨congrArg (fun table => weightedTableCoalesce (weightedTablePushforward markedTowerSourceMFullKey table)) reduced.1,reduced.2⟩

noncomputable def markedTowerFFLevelQuery (request : MarkedTowerSourceLevelRequest)
    (cache : MarkedTowerFFContext K V) : MarkedTowerSourceLevelResponse×MarkedTowerFFContext K V :=
  match request with
  | .root size mu chi => let run := markedTowerFFRCached size mu chi cache; (.inl run.1,run.2)
  | .reduced size mu chi => let run := markedTowerFFMCached size mu chi cache; (.inr run.1,run.2)
  | .full size mu chi => let run := markedTowerFFMFullCached size mu chi cache; (.inr run.1,run.2)

theorem marked_tower_FF_query_ENTIRE_simulation (request : MarkedTowerSourceLevelRequest) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFLevelQuery request) (markedTowerSourceLevelQuery request) := by
  intro cache
  cases request with
  | root size mu chi =>
    have run := marked_tower_FF_R_ENTIRE_simulation size mu chi cache
    exact ⟨congrArg Sum.inl run.1,run.2⟩
  | reduced size mu chi =>
    have run := marked_tower_FF_M_ENTIRE_simulation size mu chi cache
    exact ⟨congrArg Sum.inr run.1,run.2⟩
  | full size mu chi =>
    have run := marked_tower_FF_M_full_ENTIRE_simulation size mu chi cache
    exact ⟨congrArg Sum.inr run.1,run.2⟩

noncomputable def markedTowerFFLevelRequests : List MarkedTowerSourceLevelRequest →
    MarkedTowerFFContext K V → List MarkedTowerSourceLevelResponse×MarkedTowerFFContext K V
  | [],cache => ([],cache)
  | request::requests,cache =>
    let head := markedTowerFFLevelQuery request cache
    let tail := markedTowerFFLevelRequests requests head.2
    (head.1::tail.1,tail.2)

/-- Exact execution coupling for arbitrary mixed R/M/FULL histories. -/
theorem marked_tower_FF_requests_ENTIRE_simulation (requests : List MarkedTowerSourceLevelRequest) :
    MarkedTowerFFRunSimulates (K:=K) (V:=V) (markedTowerFFLevelRequests requests) (markedTowerSourceLevelRequests requests) := by
  intro cache
  induction requests generalizing cache with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons request requests ih =>
    have head := marked_tower_FF_query_ENTIRE_simulation request cache
    have tail := ih (markedTowerFFLevelQuery request cache).2
    rw [head.2.1] at tail
    exact ⟨by change (markedTowerFFLevelQuery request cache).1::_=_; rw [head.1,tail.1]; rfl,
      tail.2.1,tail.2.2.trans head.2.2⟩

noncomputable def MarkedTowerFFLevelQueryAssertions (request : MarkedTowerSourceLevelRequest)
    (cache : MarkedTowerFFContext K V) : Prop :=
  match request with
  | .root size mu chi => ∀ row∈markedTowerSourceRAccumulator (markedTowerFFRawSource size mu chi false cache).1,
      row.2%(markedTowerSourceWordPermutations row.1).length=0
  | .reduced size mu chi | .full size mu chi => ∀ row∈markedTowerSourceMAccumulator (markedTowerFFRawSource size mu chi true cache).1,
      row.2%(markedTowerSourceWordPermutations row.1.2).length=0

theorem marked_tower_FF_query_assertions_ENTIRE_simulation (request : MarkedTowerSourceLevelRequest)
    (cache : MarkedTowerFFContext K V) :
    MarkedTowerFFLevelQueryAssertions request cache ↔
      MarkedTowerSourceLevelQueryAssertions request (markedTowerFFContextView cache) := by
  cases request <;>
    simp only [MarkedTowerFFLevelQueryAssertions,MarkedTowerSourceLevelQueryAssertions,
      (marked_tower_FF_raw_ENTIRE_simulation _ _ _ _ cache).1]

noncomputable def MarkedTowerFFLevelRequestsAssertions : List MarkedTowerSourceLevelRequest →
    MarkedTowerFFContext K V → Prop
  | [],_ => True
  | request::requests,cache => MarkedTowerFFLevelQueryAssertions request cache ∧
      MarkedTowerFFLevelRequestsAssertions requests (markedTowerFFLevelQuery request cache).2

theorem marked_tower_FF_requests_assertions_ENTIRE_simulation (requests : List MarkedTowerSourceLevelRequest)
    (cache : MarkedTowerFFContext K V) :
    MarkedTowerFFLevelRequestsAssertions requests cache ↔
      MarkedTowerSourceLevelRequestsAssertions requests (markedTowerFFContextView cache) := by
  induction requests generalizing cache with
  | nil => rfl
  | cons request requests ih =>
    simp only [MarkedTowerFFLevelRequestsAssertions,MarkedTowerSourceLevelRequestsAssertions,
      marked_tower_FF_query_assertions_ENTIRE_simulation,ih,
      (marked_tower_FF_query_ENTIRE_simulation request cache).2.1]

/-- Every complete dictionary and wrapper assertion is correct at its actual
    evolving FF/LRU state, while EVERY foreign entry is retained. -/
theorem marked_tower_FF_requests_ENTIRE_dictionary (requests : List MarkedTowerSourceLevelRequest)
    (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) :
    MarkedTowerSourceLevelResponsesPerm (markedTowerFFLevelRequests requests cache).1
      (requests.map markedTowerSourceLevelColdResponse) ∧
    MarkedTowerFFCacheModels (markedTowerFFLevelRequests requests cache).2 ∧
    MarkedTowerFFLevelRequestsAssertions requests cache ∧
    markedTowerFFForeignView (markedTowerFFLevelRequests requests cache).2=markedTowerFFForeignView cache := by
  have sim := marked_tower_FF_requests_ENTIRE_simulation requests cache
  have run := marked_tower_source_level_requests_ENTIRE_dictionary requests (markedTowerFFContextView cache) models
  refine ⟨?_,?_,(marked_tower_FF_requests_assertions_ENTIRE_simulation requests cache).mpr run.2.2,sim.2.2⟩
  · rw [sim.1]; exact run.1
  · change MarkedTowerLevelSourceCacheModels _
    rw [sim.2.1]; exact run.2.1

/-- The actual absent-file cold start has neither asm initialization nor memo rows. -/
def markedTowerFFColdCache : MarkedTowerFFContext K V := ⟨[],[]⟩

theorem marked_tower_FF_ENTIRE_cold_models :
    MarkedTowerFFCacheModels (markedTowerFFColdCache (K:=K) (V:=V)) :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _,marked_tower_assembly_ENTIRE_cold_models⟩

universe uFF
section OriginalFibers
variable {P : Type uFF} {h : P} {marks children : P → Prop}
    (listing : FiniteListing P)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {v : P // children v})

theorem marked_tower_FF_R_ENTIRE_original_getter
    (colors : LevelSlotColorSpec h marks children none)
    (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) (wanted : List Nat) :
    weightedTableLookup (markedTowerFFRCached (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) cache).1 wanted=
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) none)
      (fun graph => markedTowerRootDegreeWordRaw (markedTowerActualRootDegreeWord listing indexing graph)=wanted)⟩ : Int) := by
  rw [(marked_tower_FF_R_ENTIRE_simulation _ _ _ cache).1]
  exact marked_tower_source_R_cached_ENTIRE_original_getter listing colors indexing
    (markedTowerFFContextView cache) models wanted

variable {r : P}
theorem marked_tower_FF_M_ENTIRE_original_getter
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerFFMCached (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) cache).1 wanted=
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
      (fun graph => markedTowerNativeMKey (levelActualNamedReturnCoordinateInputKey listing indexing true graph)=wanted)⟩ : Int) := by
  rw [(marked_tower_FF_M_ENTIRE_simulation _ _ _ cache).1]
  exact marked_tower_source_M_cached_ENTIRE_original_getter listing colors indexing
    (markedTowerFFContextView cache) models wanted

theorem marked_tower_FF_M_full_ENTIRE_original_getter
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) (wanted : MarkedTowerNativeMKey) :
    weightedTableLookup (markedTowerFFMFullCached (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) cache).1 wanted=
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun v => marks v ∨ children v) (some r))
      (fun graph => markedTowerNativeMKey (levelActualNamedChildInputKey listing indexing graph)=wanted)⟩ : Int) := by
  rw [(marked_tower_FF_M_full_ENTIRE_simulation _ _ _ cache).1]
  exact marked_tower_source_M_full_cached_ENTIRE_original_getter listing colors indexing
    (markedTowerFFContextView cache) models wanted
end OriginalFibers

end FFExecution
end ReducibleFlow.Formal

-- FR529: both actual heterogeneous runtime dictionaries throughout whole graph/root execution.

namespace ReducibleFlow.Formal
open Classical

/-- Independent runtime dictionaries _ff_state and _tt_state, plus the separate
    mapped-slot LRU. Foreign key and payload types of the two dictionaries are independent. -/
structure MarkedTowerFullContext (F G K V : Type) where
  ff : MarkedTowerFFContext F G
  tt : MarkedTowerContextDictionary K V

noncomputable def markedTowerFullContextView {F G K V : Type} (cache : MarkedTowerFullContext F G K V) :
    MarkedTowerSourceContext K V := ⟨markedTowerFFContextView cache.ff,cache.tt⟩

section FullExecution
variable {F G K V : Type}


def MarkedTowerFullRunSimulates {A : Type}
    (actual : MarkedTowerFullContext F G K V → A×MarkedTowerFullContext F G K V)
    (split : MarkedTowerSourceContext K V → A×MarkedTowerSourceContext K V) : Prop :=
  ∀ cache, (actual cache).1=(split (markedTowerFullContextView cache)).1 ∧
    markedTowerFullContextView (actual cache).2=(split (markedTowerFullContextView cache)).2 ∧
    markedTowerFFForeignView (actual cache).2.ff=markedTowerFFForeignView cache.ff

def markedTowerFullPure {A : Type} (value : A) (cache : MarkedTowerFullContext F G K V) := (value,cache)

def markedTowerFullBind {A B : Type}
    (run : MarkedTowerFullContext F G K V → A×MarkedTowerFullContext F G K V)
    (next : A → MarkedTowerFullContext F G K V → B×MarkedTowerFullContext F G K V)
    (cache : MarkedTowerFullContext F G K V) :=
  let first := run cache
  next first.1 first.2

def markedTowerFullFlatMap {I A : Type}
    (branch : I → MarkedTowerFullContext F G K V → List A×MarkedTowerFullContext F G K V) :
    List I → MarkedTowerFullContext F G K V → List A×MarkedTowerFullContext F G K V
  | [],cache => ([],cache)
  | first::rest,cache =>
    let head := branch first cache
    let tail := markedTowerFullFlatMap branch rest head.2
    (head.1++tail.1,tail.2)

theorem marked_tower_full_ENTIRE_pure {A : Type} (value : A) :
    MarkedTowerFullRunSimulates (F:=F) (G:=G) (K:=K) (V:=V) (markedTowerFullPure value) (markedTowerContextPure value) :=
  fun _ => ⟨rfl,rfl,rfl⟩

theorem marked_tower_full_ENTIRE_bind {A B : Type}
    (run : MarkedTowerFullContext F G K V → A×MarkedTowerFullContext F G K V)
    (reference : MarkedTowerSourceContext K V → A×MarkedTowerSourceContext K V)
    (next : A → MarkedTowerFullContext F G K V → B×MarkedTowerFullContext F G K V)
    (after : A → MarkedTowerSourceContext K V → B×MarkedTowerSourceContext K V)
    (first : MarkedTowerFullRunSimulates run reference)
    (second : ∀ a,MarkedTowerFullRunSimulates (next a) (after a)) :
    MarkedTowerFullRunSimulates (markedTowerFullBind run next) (markedTowerContextBind reference after) := by
  intro cache
  have head := first cache
  have tail := second (run cache).1 (run cache).2
  dsimp only [markedTowerFullBind,markedTowerContextBind]
  rw [head.2.1] at tail
  refine ⟨?_,?_,tail.2.2.trans head.2.2⟩
  · simpa only [head.1] using tail.1
  · simpa only [head.1] using tail.2.1

theorem marked_tower_full_ENTIRE_flatMap {I A : Type}
    (branch : I → MarkedTowerFullContext F G K V → List A×MarkedTowerFullContext F G K V)
    (reference : I → MarkedTowerSourceContext K V → List A×MarkedTowerSourceContext K V)
    (correct : ∀ i,MarkedTowerFullRunSimulates (branch i) (reference i)) (rows : List I) :
    MarkedTowerFullRunSimulates (markedTowerFullFlatMap branch rows)
      (markedTowerContextFlatMap reference rows) := by
  induction rows with
  | nil => exact fun _ => ⟨rfl,rfl,rfl⟩
  | cons row rows ih =>
    intro cache
    have head := correct row cache
    have tail := ih (branch row cache).2
    dsimp only [markedTowerFullFlatMap,markedTowerContextFlatMap]
    rw [head.2.1] at tail
    exact ⟨by rw [head.1,tail.1],tail.2.1,tail.2.2.trans head.2.2⟩

abbrev MarkedTowerFullWQuery (F G K V : Type) := (size marks : Nat) → Bool → (depth : Nat) →
  MarkedTowerFullContext F G K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerFullContext F G K V

noncomputable def markedTowerFullMQuery (size mu chi : Nat) (cache : MarkedTowerFullContext F G K V) :=
  let run := markedTowerFFMCached size mu chi cache.ff
  (run.1,{cache with ff:=run.2})

theorem marked_tower_full_M_ENTIRE_simulation (size mu chi : Nat) :
    MarkedTowerFullRunSimulates (F:=F) (G:=G) (K:=K) (V:=V) (markedTowerFullMQuery size mu chi)
      (markedTowerContextMQuery size mu chi) := by
  intro cache
  have sim := marked_tower_FF_M_ENTIRE_simulation size mu chi cache.ff
  exact ⟨sim.1,congrArg (fun levels => MarkedTowerSourceContext.mk levels cache.tt) sim.2.1,sim.2.2⟩

noncomputable def markedTowerFullWChildrenRec (query : MarkedTowerFullWQuery F G K V) (depth : Nat) :
    List (Nat×Bool) → Nat → Nat → Nat → (Fin depth → Nat) → Int → MarkedTowerFullContext F G K V →
      FiniteWeightedTable (Fin depth → Nat)×MarkedTowerFullContext F G K V
  | [],size,proper,_,acc,weight,cache => (if size=0 ∧ proper=0 then [(acc,weight)] else [],cache)
  | input::inputs,size,proper,free,acc,weight,cache =>
    markedTowerFullFlatMap (fun childSize =>
      markedTowerFullFlatMap (fun childMarks =>
        markedTowerFullFlatMap (fun childEntry =>
          markedTowerFullBind (query childSize childMarks childEntry (depth+1)) (fun sub =>
            markedTowerFullFlatMap (fun entry =>
              markedTowerFullWChildrenRec query depth inputs (size-childSize) (proper-childMarks)
                (free-(childSize-childMarks)) (fun j => acc j+entry.1 j) (weight*entry.2))
              (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input sub)))
          boolListing.elements)
        (List.range' 1 (min proper childSize)))
      (List.range' 2 (size-1)) cache

noncomputable def markedTowerFullWChildrenDictionary (query : MarkedTowerFullWQuery F G K V) (depth : Nat)
    (inputs : List (Nat×Bool)) (remaining proper free : Nat) :
    MarkedTowerFullContext F G K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerFullContext F G K V :=
  markedTowerFullBind
    (markedTowerFullWChildrenRec query depth inputs remaining proper free (fun _ => 0) 1)
    (fun entries => markedTowerFullPure (markedTowerHistogramAccumulate entries))

noncomputable def markedTowerFullWMItem (query : MarkedTowerFullWQuery F G K V)
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat) (entry : MarkedTowerNativeMKey×Int) :
    MarkedTowerFullContext F G K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerFullContext F G K V :=
  markedTowerFullBind (markedTowerFullWChildrenDictionary query depth entry.1.2
    (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))))
    (fun combs => markedTowerFullPure (markedTowerNativeWMItemFromChildren size marks em sigma sing depth entry combs))

noncomputable def markedTowerFullWTmp (query : MarkedTowerFullWQuery F G K V)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerFullContext F G K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerFullContext F G K V :=
  if MarkedTowerNativeWGroupRejected size marks em sigma sing j then markedTowerFullPure [] else
    markedTowerFullBind (markedTowerFullMQuery (sing+sigma+j+1) sigma j) (fun table =>
      if markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then markedTowerFullPure [] else
        markedTowerFullBind
          (markedTowerFullFlatMap (markedTowerFullWMItem query size marks em sigma sing depth) table)
          (fun entries => markedTowerFullPure (markedTowerHistogramAccumulate entries)))

noncomputable def markedTowerFullWDividedGroup (query : MarkedTowerFullWQuery F G K V)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerFullContext F G K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerFullContext F G K V :=
  markedTowerFullBind (markedTowerFullWTmp query size marks em sigma sing j depth)
    (fun entries => markedTowerFullPure (entries.map (fun entry => (entry.1,entry.2/(Factorial j : Int)))))

noncomputable def markedTowerFullWOut (query : MarkedTowerFullWQuery F G K V)
    (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerFullContext F G K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerFullContext F G K V :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    markedTowerFullBind (markedTowerFullFlatMap (fun sigma =>
      markedTowerFullFlatMap (fun j =>
        markedTowerFullFlatMap (fun sing => markedTowerFullWDividedGroup query size marks em sigma sing j depth)
          (List.range size))
        (List.range (marks-bitValue em+1)))
      (List.range (marks-bitValue em+1)))
      (fun entries => markedTowerFullPure (markedTowerHistogramAccumulate entries))
  else markedTowerFullPure []

theorem marked_tower_full_children_ENTIRE_simulation
    (query : MarkedTowerFullWQuery F G K V) (reference : MarkedTowerContextWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerFullRunSimulates (query size marks em depth)
      (reference size marks em depth)) (depth : Nat) (inputs : List (Nat×Bool))
    (remaining proper free : Nat) (acc : Fin depth → Nat) (weight : Int) :
    MarkedTowerFullRunSimulates
      (markedTowerFullWChildrenRec query depth inputs remaining proper free acc weight)
      (markedTowerContextWChildrenRec reference depth inputs remaining proper free acc weight) := by
  induction inputs generalizing remaining proper free acc weight with
  | nil => exact fun _ => ⟨rfl,rfl,rfl⟩
  | cons input inputs ih =>
    simp only [markedTowerFullWChildrenRec,markedTowerContextWChildrenRec]
    apply marked_tower_full_ENTIRE_flatMap
    intro childSize
    apply marked_tower_full_ENTIRE_flatMap
    intro childMarks
    apply marked_tower_full_ENTIRE_flatMap
    intro childEntry
    apply marked_tower_full_ENTIRE_bind _ _ _ _ (callback childSize childMarks childEntry (depth+1))
    intro sub
    apply marked_tower_full_ENTIRE_flatMap
    intro entry
    exact ih _ _ _ _ _

theorem marked_tower_full_children_dictionary_ENTIRE_simulation
    (query : MarkedTowerFullWQuery F G K V) (reference : MarkedTowerContextWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerFullRunSimulates (query size marks em depth)
      (reference size marks em depth)) (depth : Nat) (inputs : List (Nat×Bool)) (remaining proper free : Nat) :
    MarkedTowerFullRunSimulates (markedTowerFullWChildrenDictionary query depth inputs remaining proper free)
      (markedTowerContextWChildrenDictionary reference depth inputs remaining proper free) :=
  marked_tower_full_ENTIRE_bind _ _ _ _
    (marked_tower_full_children_ENTIRE_simulation query reference callback depth inputs remaining proper free _ _)
    (fun _ => marked_tower_full_ENTIRE_pure _)

theorem marked_tower_full_W_item_ENTIRE_simulation
    (query : MarkedTowerFullWQuery F G K V) (reference : MarkedTowerContextWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerFullRunSimulates (query size marks em depth)
      (reference size marks em depth))
    (size marks : Nat) (em : Bool) (sigma sing depth : Nat) (entry : MarkedTowerNativeMKey×Int) :
    MarkedTowerFullRunSimulates (markedTowerFullWMItem query size marks em sigma sing depth entry)
      (markedTowerContextWMItem reference size marks em sigma sing depth entry) :=
  marked_tower_full_ENTIRE_bind _ _ _ _
    (marked_tower_full_children_dictionary_ENTIRE_simulation query reference callback depth _ _ _ _)
    (fun _ => marked_tower_full_ENTIRE_pure _)

theorem marked_tower_full_W_tmp_ENTIRE_simulation
    (query : MarkedTowerFullWQuery F G K V) (reference : MarkedTowerContextWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerFullRunSimulates (query size marks em depth)
      (reference size marks em depth)) (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerFullRunSimulates (markedTowerFullWTmp query size marks em sigma sing j depth)
      (markedTowerContextWTmp reference size marks em sigma sing j depth) := by
  unfold markedTowerFullWTmp markedTowerContextWTmp
  split
  · exact marked_tower_full_ENTIRE_pure _
  · apply marked_tower_full_ENTIRE_bind _ _ _ _ (marked_tower_full_M_ENTIRE_simulation _ _ _)
    intro table
    split
    · exact marked_tower_full_ENTIRE_pure _
    · apply marked_tower_full_ENTIRE_bind _ _ _ _
        (marked_tower_full_ENTIRE_flatMap _ _
          (fun entry => marked_tower_full_W_item_ENTIRE_simulation query reference callback _ _ _ _ _ _ entry) table)
      exact fun _ => marked_tower_full_ENTIRE_pure _

theorem marked_tower_full_W_group_ENTIRE_simulation
    (query : MarkedTowerFullWQuery F G K V) (reference : MarkedTowerContextWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerFullRunSimulates (query size marks em depth)
      (reference size marks em depth)) (size marks : Nat) (em : Bool) (sigma sing j depth : Nat) :
    MarkedTowerFullRunSimulates (markedTowerFullWDividedGroup query size marks em sigma sing j depth)
      (markedTowerContextWDividedGroup reference size marks em sigma sing j depth) :=
  marked_tower_full_ENTIRE_bind _ _ _ _
    (marked_tower_full_W_tmp_ENTIRE_simulation query reference callback _ _ _ _ _ _ _)
    (fun _ => marked_tower_full_ENTIRE_pure _)

theorem marked_tower_full_W_out_ENTIRE_simulation
    (query : MarkedTowerFullWQuery F G K V) (reference : MarkedTowerContextWQuery K V)
    (callback : ∀ size marks em depth,MarkedTowerFullRunSimulates (query size marks em depth)
      (reference size marks em depth)) (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerFullRunSimulates (markedTowerFullWOut query size marks em depth)
      (markedTowerContextWOut reference size marks em depth) := by
  unfold markedTowerFullWOut markedTowerContextWOut
  split
  · apply marked_tower_full_ENTIRE_bind _ _ _ _
    · apply marked_tower_full_ENTIRE_flatMap
      intro sigma
      apply marked_tower_full_ENTIRE_flatMap
      intro j
      apply marked_tower_full_ENTIRE_flatMap
      intro sing
      exact marked_tower_full_W_group_ENTIRE_simulation query reference callback _ _ _ _ _ _ _
    · exact fun _ => marked_tower_full_ENTIRE_pure _
  · exact marked_tower_full_ENTIRE_pure _


noncomputable def markedTowerFullWFuel : Nat → MarkedTowerFullWQuery F G K V
  | 0,size,marks,em,depth,cache => ((markedTowerContextFindW (size,marks,em,depth) cache.tt).getD [],cache)
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerContextFindW (size,marks,em,depth) cache.tt with
    | some table => (table,cache)
    | none =>
      let fresh := markedTowerFullWOut (markedTowerFullWFuel fuel) size marks em depth cache
      (fresh.1,{fresh.2 with tt:=markedTowerContextStoreW (size,marks,em,depth) fresh.1 fresh.2.tt})

theorem marked_tower_full_W_fuel_ENTIRE_simulation (fuel size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerFullRunSimulates (F:=F) (G:=G) (K:=K) (V:=V) (markedTowerFullWFuel fuel size marks em depth)
      (markedTowerContextWFuel fuel size marks em depth) := by
  induction fuel generalizing size marks em depth with
  | zero => exact fun _ => ⟨rfl,rfl,rfl⟩
  | succ fuel ih =>
    intro cache
    cases found : markedTowerContextFindW (size,marks,em,depth) cache.tt with
    | some table =>
      simp only [markedTowerFullWFuel,markedTowerContextWFuel,markedTowerFullContextView,found]
      exact ⟨trivial,trivial,trivial⟩
    | none =>
      have body := marked_tower_full_W_out_ENTIRE_simulation (markedTowerFullWFuel fuel)
        (markedTowerContextWFuel fuel) (fun _ _ _ _ => ih _ _ _ _) size marks em depth cache
      simp only [markedTowerFullWFuel,markedTowerContextWFuel,markedTowerFullContextView,found]
      refine ⟨body.1,?_,body.2.2⟩
      change {markedTowerFullContextView (markedTowerFullWOut (markedTowerFullWFuel fuel) size marks em depth cache).2 with
        tt:=markedTowerContextStoreW (size,marks,em,depth)
          (markedTowerFullWOut (markedTowerFullWFuel fuel) size marks em depth cache).1
          (markedTowerFullContextView (markedTowerFullWOut (markedTowerFullWFuel fuel) size marks em depth cache).2).tt}=_
      rw [body.1,body.2.1]
      rfl

noncomputable def markedTowerFullW (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerFullContext F G K V → FiniteWeightedTable (Fin depth → Nat)×MarkedTowerFullContext F G K V :=
  markedTowerFullWFuel (size+1) size marks em depth

theorem marked_tower_full_W_ENTIRE_simulation (size marks : Nat) (em : Bool) (depth : Nat) :
    MarkedTowerFullRunSimulates (F:=F) (G:=G) (K:=K) (V:=V) (markedTowerFullW size marks em depth)
      (markedTowerContextW size marks em depth) :=
  marked_tower_full_W_fuel_ENTIRE_simulation (size+1) size marks em depth


def MarkedTowerFullCacheModels (cache : MarkedTowerFullContext F G K V) : Prop :=
  MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView (markedTowerFullContextView cache))

/-- EVERY original mixed-entry signature fiber is counted by the direct
    two-dictionary execution, retaining both complete runtime states. -/
theorem marked_tower_full_W_ENTIRE_original_graph_census
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat) (cache : MarkedTowerFullContext F G K V)
    (models : MarkedTowerFullCacheModels cache) :
    let run := markedTowerFullW vertices.elements.length (selectionSize vertices.elements marks)
      (decide (marks entry)) (depth+1) cache
    (finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩ : Int)=
      standaloneCfgDictionaryRead run.1 hist ∧
      MarkedTowerFullCacheModels run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView run.2.tt=markedTowerContextForeignView cache.tt := by
  have sim := marked_tower_full_W_ENTIRE_simulation (F:=F) (G:=G) (K:=K) (V:=V)
    vertices.elements.length (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) cache
  have original := marked_tower_context_W_ENTIRE_original_graph_census vertices entry marks depth hist
    (markedTowerFullContextView cache) models
  refine ⟨?_,?_,?_,sim.2.2,?_⟩
  · rw [sim.1]; exact original.1
  · change MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView _)
    rw [sim.2.1]; exact original.2.1
  · change markedTowerContextWView (markedTowerFullContextView cache).tt ⊆
      markedTowerContextWView (markedTowerFullContextView (markedTowerFullW _ _ _ _ cache).2).tt
    rw [sim.2.1]; exact original.2.2.1
  · change markedTowerContextForeignView (markedTowerFullContextView (markedTowerFullW _ _ _ _ cache).2).tt=_
    rw [sim.2.1]; exact original.2.2.2

noncomputable def markedTowerFullRawFlatRootCensus (plain proper : Nat)
    (cache : MarkedTowerFullContext F G K V) : Nat×MarkedTowerFullContext F G K V :=
  let run := markedTowerFFRawSource (plain+proper) proper 0 false cache.ff
  ((weightedTableObservation run.1 (fun _ => 1)).toNat,{cache with ff:=run.2})

noncomputable def markedTowerFullRecursiveRootRTraversal (parent remaining proper free : Nat) :
    FiniteWeightedTable (List Nat) → MarkedTowerFullContext F G K V → Int×MarkedTowerFullContext F G K V
  | [],cache => (0,cache)
  | entry::entries,cache =>
    let children := markedTowerFullWChildrenDictionary markedTowerFullW 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache
    let tail := markedTowerFullRecursiveRootRTraversal parent remaining proper free entries children.2
    (entry.2*standaloneCfgDictionaryRead children.1 (fun i => Fin.elim0 i)+tail.1,tail.2)

noncomputable def markedTowerFullLiteralRootGroup (plain proper sigma sing j : Nat)
    (cache : MarkedTowerFullContext F G K V) : Int×MarkedTowerFullContext F G K V :=
  if proper-sigma<j ∨ plain+proper-sigma-sing<2*j then (0,cache) else
  let root := markedTowerFFRCached (sing+sigma+j) sigma j cache.ff
  let updated : MarkedTowerFullContext F G K V := {cache with ff:=root.2}
  if root.1=[] then (0,updated) else
  let lf := Binomial plain sing*Binomial proper sigma
  if lf=0 then (0,updated) else
  let run := markedTowerFullRecursiveRootRTraversal (plain+proper+1) (plain+proper-sigma-sing)
    (proper-sigma) (plain-sing) root.1 updated
  ((lf : Int)*run.1,run.2)

noncomputable def markedTowerFullLiteralRootGroupRun (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerFullContext F G K V → Nat×MarkedTowerFullContext F G K V
  | [],cache => (0,cache)
  | group::groups,cache =>
    let head := markedTowerFullLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache
    let tail := markedTowerFullLiteralRootGroupRun plain proper groups head.2
    ((head.1/(Factorial group.2.1 : Int)).toNat+tail.1,tail.2)

noncomputable def markedTowerFullLiteralRootCensus (plain proper : Nat)
    (cache : MarkedTowerFullContext F G K V) : Nat×MarkedTowerFullContext F G K V :=
  let flat := markedTowerFullRawFlatRootCensus plain proper cache
  let nonflat := markedTowerFullLiteralRootGroupRun plain proper
    (markedTowerSourceLiteralRootGroups plain proper) flat.2
  (flat.1+nonflat.1,nonflat.2)

theorem marked_tower_full_raw_flat_ENTIRE_simulation (plain proper : Nat) :
    MarkedTowerFullRunSimulates (F:=F) (G:=G) (K:=K) (V:=V) (markedTowerFullRawFlatRootCensus plain proper)
      (markedTowerContextRawFlatRootCensus plain proper) := by
  intro cache
  have sim := marked_tower_FF_raw_ENTIRE_simulation (plain+proper) proper 0 false cache.ff
  exact ⟨congrArg (fun table => (weightedTableObservation table (fun _ => 1)).toNat) sim.1,
    congrArg (fun levels => MarkedTowerSourceContext.mk levels cache.tt) sim.2.1,sim.2.2⟩

theorem marked_tower_full_root_traversal_ENTIRE_simulation (parent remaining proper free : Nat)
    (entries : FiniteWeightedTable (List Nat)) :
    MarkedTowerFullRunSimulates (F:=F) (G:=G) (K:=K) (V:=V)
      (markedTowerFullRecursiveRootRTraversal parent remaining proper free entries)
      (markedTowerContextRecursiveRootRTraversal parent remaining proper free entries) := by
  induction entries with
  | nil => exact fun _ => ⟨rfl,rfl,rfl⟩
  | cons entry entries ih =>
    intro cache
    have children := marked_tower_full_children_dictionary_ENTIRE_simulation
      (markedTowerFullW (K:=K) (V:=V)) markedTowerContextW
      (fun size marks em depth => marked_tower_full_W_ENTIRE_simulation size marks em depth)
      0 (entry.1.map (fun t => (t,false))) remaining proper free cache
    have tail := ih (markedTowerFullWChildrenDictionary markedTowerFullW 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache).2
    rw [children.2.1] at tail
    exact ⟨by change entry.2*standaloneCfgDictionaryRead _ _+_=_
              rw [children.1,tail.1]; rfl,tail.2.1,tail.2.2.trans children.2.2⟩

theorem marked_tower_full_root_group_ENTIRE_simulation (plain proper sigma sing j : Nat) :
    MarkedTowerFullRunSimulates (F:=F) (G:=G) (K:=K) (V:=V) (markedTowerFullLiteralRootGroup plain proper sigma sing j)
      (markedTowerContextLiteralRootGroup plain proper sigma sing j) := by
  intro cache
  have root := marked_tower_FF_R_ENTIRE_simulation (sing+sigma+j) sigma j cache.ff
  have updated : markedTowerFullContextView {cache with ff:=(markedTowerFFRCached (sing+sigma+j) sigma j cache.ff).2}=
      {(markedTowerFullContextView cache) with levels:=(markedTowerSourceRCached (sing+sigma+j) sigma j
        (markedTowerFFContextView cache.ff)).2} :=
    congrArg (fun levels => MarkedTowerSourceContext.mk levels cache.tt) root.2.1
  unfold markedTowerFullLiteralRootGroup markedTowerContextLiteralRootGroup
  split
  · exact ⟨rfl,rfl,rfl⟩
  · dsimp only [markedTowerFullContextView]
    simp only [root.1]
    split
    · exact ⟨rfl,updated,root.2.2⟩
    · split
      · exact ⟨rfl,updated,root.2.2⟩
      · have sim := marked_tower_full_root_traversal_ENTIRE_simulation
          (plain+proper+1) (plain+proper-sigma-sing) (proper-sigma) (plain-sing)
          (markedTowerSourceRCached (sing+sigma+j) sigma j (markedTowerFFContextView cache.ff)).1
          {cache with ff:=(markedTowerFFRCached (sing+sigma+j) sigma j cache.ff).2}
        rw [updated] at sim
        exact ⟨congrArg (fun v : Int => ((Binomial plain sing*Binomial proper sigma : Nat) : Int)*v)
          sim.1,sim.2.1,sim.2.2.trans root.2.2⟩

theorem marked_tower_full_root_groups_ENTIRE_simulation (plain proper : Nat) (groups : List (Nat×Nat×Nat)) :
    MarkedTowerFullRunSimulates (F:=F) (G:=G) (K:=K) (V:=V) (markedTowerFullLiteralRootGroupRun plain proper groups)
      (markedTowerContextLiteralRootGroupRun plain proper groups) := by
  induction groups with
  | nil => exact fun _ => ⟨rfl,rfl,rfl⟩
  | cons group groups ih =>
    intro cache
    have head := marked_tower_full_root_group_ENTIRE_simulation plain proper group.1 group.2.2 group.2.1 cache
    have tail := ih (markedTowerFullLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache).2
    rw [head.2.1] at tail
    exact ⟨by change (_/(Factorial group.2.1 : Int)).toNat+_=_
              rw [head.1,tail.1]; rfl,tail.2.1,tail.2.2.trans head.2.2⟩


theorem marked_tower_full_root_ENTIRE_simulation (plain proper : Nat) :
    MarkedTowerFullRunSimulates (F:=F) (G:=G) (K:=K) (V:=V) (markedTowerFullLiteralRootCensus plain proper)
      (markedTowerContextLiteralRootCensus plain proper) := by
  intro cache
  have flat := marked_tower_full_raw_flat_ENTIRE_simulation plain proper cache
  have nonflat := marked_tower_full_root_groups_ENTIRE_simulation plain proper
    (markedTowerSourceLiteralRootGroups plain proper) (markedTowerFullRawFlatRootCensus plain proper cache).2
  rw [flat.2.1] at nonflat
  exact ⟨by change (markedTowerFullRawFlatRootCensus plain proper cache).1+_=_
            rw [flat.1,nonflat.1]; rfl,nonflat.2.1,nonflat.2.2.trans flat.2.2⟩


noncomputable def MarkedTowerFullRootParentAssertions (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerFullContext F G K V → Prop
  | [],_ => True
  | group::groups,cache =>
    let head := markedTowerFullLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache
    head.1%(Factorial group.2.1 : Int)=0 ∧ MarkedTowerFullRootParentAssertions plain proper groups head.2

theorem marked_tower_full_parent_assertions_ENTIRE_simulation (plain proper : Nat) (groups : List (Nat×Nat×Nat))
    (cache : MarkedTowerFullContext F G K V) :
    MarkedTowerFullRootParentAssertions plain proper groups cache ↔
      MarkedTowerContextRootParentAssertions plain proper groups (markedTowerFullContextView cache) := by
  induction groups generalizing cache with
  | nil => rfl
  | cons group groups ih =>
    have head := marked_tower_full_root_group_ENTIRE_simulation plain proper group.1 group.2.2 group.2.1 cache
    change _%_=0 ∧ _ ↔ _%_=0 ∧ _
    rw [head.1,ih,head.2.1]

/-- The whole literal no-disk branch retains both runtime dictionaries and
    the separate LRU, with all actual warm M/R/raw calls at their evolving states. -/
theorem marked_tower_full_root_ENTIRE_execution (plain proper : Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    let run := markedTowerFullLiteralRootCensus plain proper cache
    run.1=markedTowerNativeRootKeyFirstCensus plain proper ∧
      MarkedTowerFullCacheModels run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView run.2.tt=markedTowerContextForeignView cache.tt := by
  have full := marked_tower_full_root_ENTIRE_simulation plain proper cache
  have context := marked_tower_context_root_ENTIRE_simulation plain proper (markedTowerFullContextView cache)
  have original := marked_tower_source_literal_root_ENTIRE_execution plain proper
    (markedTowerSourceContextView (markedTowerFullContextView cache)) models
  refine ⟨full.1.trans (context.1.trans original.1),?_,?_,full.2.2,?_⟩
  · change MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView _)
    rw [full.2.1,context.2.1]; exact original.2.1
  · change (markedTowerSourceContextView (markedTowerFullContextView cache)).w ⊆
      (markedTowerSourceContextView (markedTowerFullContextView (markedTowerFullLiteralRootCensus plain proper cache).2)).w
    rw [full.2.1,context.2.1]; exact original.2.2
  · change markedTowerContextForeignView (markedTowerFullContextView (markedTowerFullLiteralRootCensus plain proper cache).2).tt=_
    rw [full.2.1]; exact context.2.2

/-- ENTIRE original physical graph stock, both modeled runtime dictionaries,
    every foreign entry and every actual root-parent division assertion.
    Complete nested assertion traces and disk branches are separate clauses. -/
theorem marked_tower_full_root_ENTIRE_original_execution_assertions
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerFullLiteralRootCensus plain proper cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerFullCacheModels run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView run.2.tt=markedTowerContextForeignView cache.tt ∧
      MarkedTowerFullRootParentAssertions plain proper (markedTowerSourceLiteralRootGroups plain proper)
        (markedTowerFullRawFlatRootCensus plain proper cache).2 := by
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have sim := marked_tower_full_root_ENTIRE_simulation plain proper cache
  have original := marked_tower_context_root_ENTIRE_original_execution_assertions
    vertices header marks (markedTowerFullContextView cache) models
  refine ⟨sim.1.trans original.1,?_,?_,sim.2.2,?_,?_⟩
  · change MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView _)
    rw [sim.2.1]; exact original.2.1
  · change markedTowerContextWView (markedTowerFullContextView cache).tt ⊆
      markedTowerContextWView (markedTowerFullContextView (markedTowerFullLiteralRootCensus plain proper cache).2).tt
    rw [sim.2.1]; exact original.2.2.1
  · change markedTowerContextForeignView (markedTowerFullContextView (markedTowerFullLiteralRootCensus plain proper cache).2).tt=_
    rw [sim.2.1]; exact original.2.2.2.1
  · apply (marked_tower_full_parent_assertions_ENTIRE_simulation plain proper _ _).mpr
    rw [(marked_tower_full_raw_flat_ENTIRE_simulation plain proper cache).2.1]
    exact original.2.2.2.2

/-- Arbitrary positive-offset-two requests execute the SAME full raw-flat-first
    recursion and thread BOTH heterogeneous dictionaries between entire counts. -/
noncomputable def markedTowerFullSelfcoreRequests :
    List Nat → MarkedTowerFullContext F G K V → List Nat×MarkedTowerFullContext F G K V
  | [],cache => ([],cache)
  | n::orders,cache =>
    let head := markedTowerFullLiteralRootCensus (n-2) 1 cache
    let tail := markedTowerFullSelfcoreRequests orders head.2
    (head.1::tail.1,tail.2)

theorem marked_tower_full_selfcore_ENTIRE_requests_execution
    (orders : List Nat) (domain : ∀ n,n∈orders → 2≤n)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    let run := markedTowerFullSelfcoreRequests orders cache
    run.1=orders.map OeisLabeledSelfcoreNumber ∧
      MarkedTowerFullCacheModels run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView run.2.tt=markedTowerContextForeignView cache.tt := by
  induction orders generalizing cache with
  | nil => exact ⟨rfl,models,fun _ member => member,rfl,rfl⟩
  | cons n orders ih =>
    have head := marked_tower_full_root_ENTIRE_execution (n-2) 1 cache models
    have count := marked_tower_native_selfcore_ENTIRE_root_count n (domain n (by simp))
    let headRun := markedTowerFullLiteralRootCensus (n-2) 1 cache
    have tail := ih (fun n member => domain n (List.mem_cons_of_mem _ member)) headRun.2 head.2.1
    refine ⟨?_,tail.2.1,fun key member => tail.2.2.1 (head.2.2.1 member),
      tail.2.2.2.1.trans head.2.2.2.1,tail.2.2.2.2.trans head.2.2.2.2⟩
    change headRun.1::_=_
    rw [head.1,count,tail.1]
    rfl

noncomputable def markedTowerFullSelfcoreIntegerSequence (nmax : Int)
    (cache : MarkedTowerFullContext F G K V) : List Nat×MarkedTowerFullContext F G K V :=
  if nmax<2 then ([],cache)
  else markedTowerFullSelfcoreRequests (List.range' 2 (nmax.toNat-1)) cache

theorem marked_tower_full_selfcore_ENTIRE_inclusive_execution
    (nmax : Int) (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    let run := markedTowerFullSelfcoreIntegerSequence nmax cache
    run.1=(List.range' 2 (nmax.toNat-1)).map OeisLabeledSelfcoreNumber ∧
      MarkedTowerFullCacheModels run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView run.2.tt=markedTowerContextForeignView cache.tt := by
  unfold markedTowerFullSelfcoreIntegerSequence
  by_cases small : nmax<2
  · rw [ite_eq_left small]
    have empty : nmax.toNat-1=0 := by omega
    rw [empty,List.range'_zero,List.map_nil]
    exact ⟨rfl,models,fun _ member => member,rfl,rfl⟩
  · rw [ite_eq_right small]
    apply marked_tower_full_selfcore_ENTIRE_requests_execution _ ?_ cache models
    intro n included
    exact ((selfcore_source_actual_integer_ENTIRE_inclusive_range nmax n).mp included).1

/-- The ACTUAL six-output selector and full two-dictionary recursive execution
    have the same entire inclusive selfcore slice, each retaining its own state. -/
theorem marked_tower_full_selfcore_ENTIRE_complete_selector_execution
    {Other : Type} (nmax : Int) (cache : MarkedTowerFullContext F G K V)
    (models : MarkedTowerFullCacheModels cache)
    (state : ValidHeaderCompleteSelectorState Other) (valid : ValidHeaderCompleteSelectorModels state) :
    let root := markedTowerFullSelfcoreIntegerSequence nmax cache
    ∃ values updated,validHeaderCompleteSelector "labeled_reducible_selfcores" nmax state=
      some (.ok (values,updated)) ∧
      values=root.1.map (fun n : Nat => (n : Int)) ∧
      ValidHeaderCompleteSelectorModels updated ∧
      updated.elections=state.elections ∧ updated.strong=state.strong ∧
      MarkedTowerFullCacheModels root.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView root.2.tt ∧
      markedTowerFFForeignView root.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView root.2.tt=markedTowerContextForeignView cache.tt := by
  obtain ⟨values,updated,run,counted,updatedModels,boundary⟩ :=
    selfcore_source_actual_integer_ENTIRE_sequence_count_models nmax state.selfcore valid.2.2.1 valid.2.2.2
  have root := marked_tower_full_selfcore_ENTIRE_inclusive_execution nmax cache models
  refine ⟨values,{state with selfcore := updated},?_,?_,
    ⟨valid.1,valid.2.1,updatedModels,boundary⟩,rfl,rfl,root.2⟩
  · change ((selfcoreSourceActualIntegerSequence nmax state.selfcore).map
      (fun result => (result.1,{state with selfcore := result.2}))).map Except.ok=_
    rw [run]; rfl
  · rw [root.1,List.map_map]
    exact counted

theorem marked_tower_full_selfcore_ENTIRE_native_table_execution
    (nmax : Int) (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    let root := markedTowerFullSelfcoreIntegerSequence nmax cache
    OeisLabeledSelfcoreNativeTable nmax=root.1.map (fun n : Nat => (n : Int)) ∧
      validHeaderCompleteSelectorNativeTable .selfcore nmax=root.1.map (fun n : Nat => (n : Int)) ∧
      MarkedTowerFullCacheModels root.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView root.2.tt ∧
      markedTowerFFForeignView root.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView root.2.tt=markedTowerContextForeignView cache.tt := by
  have root := marked_tower_full_selfcore_ENTIRE_inclusive_execution nmax cache models
  refine ⟨?_,?_,root.2⟩
  · rw [selfcore_source_actual_ENTIRE_native_table,root.1,List.map_map]
    rfl
  · rw [valid_header_complete_selector_ALL_six_native_tables,root.1,List.map_map]
    simp only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber]
    congr 2

/-- Frozen absent-file initialization of BOTH actual dictionaries and the LRU. -/
def markedTowerFullColdCache : MarkedTowerFullContext F G K V :=
  ⟨markedTowerFFColdCache,[]⟩

theorem marked_tower_full_ENTIRE_cold_models :
    MarkedTowerFullCacheModels (markedTowerFullColdCache (F:=F) (G:=G) (K:=K) (V:=V)) :=
  ⟨marked_tower_FF_ENTIRE_cold_models,marked_tower_source_W_cache_ENTIRE_empty⟩

/-- No warm-cache correctness hypothesis is needed for the complete cold
    positive-offset-two sequence, including the below-offset boundary. -/
theorem marked_tower_full_selfcore_ENTIRE_cold_native_execution (nmax : Int) :
    let run := markedTowerFullSelfcoreIntegerSequence nmax
      (markedTowerFullColdCache (F:=F) (G:=G) (K:=K) (V:=V))
    OeisLabeledSelfcoreNativeTable nmax=run.1.map (fun n : Nat => (n : Int)) ∧
      validHeaderCompleteSelectorNativeTable .selfcore nmax=run.1.map (fun n : Nat => (n : Int)) ∧
      MarkedTowerFullCacheModels run.2 ∧
      markedTowerFFForeignView run.2.ff=[] ∧ markedTowerContextForeignView run.2.tt=[] := by
  have complete := marked_tower_full_selfcore_ENTIRE_native_table_execution nmax
    (markedTowerFullColdCache (F:=F) (G:=G) (K:=K) (V:=V)) marked_tower_full_ENTIRE_cold_models
  exact ⟨complete.1,complete.2.1,complete.2.2.1,complete.2.2.2.2⟩

end FullExecution
end ReducibleFlow.Formal

-- FR530: actual evolving recursive W/wrapper assertion traces and whole graph/selector joins.

namespace ReducibleFlow.Formal
open Classical
section FullNestedAssertions
variable {F G K V : Type}

/-- Assertions at the actual evolving entry state of EVERY flat-map visit. -/
noncomputable def MarkedTowerFullVisitAssertions {I A : Type}
    (branch : I → MarkedTowerFullContext F G K V → List A×MarkedTowerFullContext F G K V)
    (checks : I → MarkedTowerFullContext F G K V → Prop) :
    List I → MarkedTowerFullContext F G K V → Prop
  | [],_ => True
  | first::rest,cache => checks first cache ∧
      MarkedTowerFullVisitAssertions branch checks rest (branch first cache).2

theorem marked_tower_full_visit_ENTIRE_actual_assertions {I A : Type}
    (branch : I → MarkedTowerFullContext F G K V → List A×MarkedTowerFullContext F G K V)
    (checks : I → MarkedTowerFullContext F G K V → Prop) (rows : List I)
    (valid : ∀ i∈rows,∀ cache,MarkedTowerFullCacheModels cache →
      checks i cache ∧ MarkedTowerFullCacheModels (branch i cache).2)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullVisitAssertions branch checks rows cache ∧
      MarkedTowerFullCacheModels (markedTowerFullFlatMap branch rows cache).2 := by
  induction rows generalizing cache with
  | nil => exact ⟨trivial,models⟩
  | cons first rest ih =>
    have head := valid first List.mem_cons_self cache models
    have tail := ih (fun i member => valid i (List.mem_cons_of_mem _ member)) _ head.2
    exact ⟨⟨head.1,tail.1⟩,tail.2⟩

noncomputable def markedTowerFullRecursiveView (cache : MarkedTowerFullContext F G K V) :
    MarkedTowerSourceRootCache := markedTowerSourceContextView (markedTowerFullContextView cache)

theorem marked_tower_full_W_fuel_ENTIRE_models (fuel size marks : Nat) (em : Bool) (depth : Nat)
    (enough : size<fuel) (cache : MarkedTowerFullContext F G K V)
    (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullCacheModels (markedTowerFullWFuel fuel size marks em depth cache).2 := by
  have full := marked_tower_full_W_fuel_ENTIRE_simulation fuel size marks em depth cache
  have context := marked_tower_context_W_fuel_ENTIRE_simulation fuel size marks em depth (markedTowerFullContextView cache)
  have source := marked_tower_source_W_fuel_ENTIRE_execution fuel size marks em depth enough
    (markedTowerFullRecursiveView cache) models
  change MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView _)
  rw [full.2.1,context.2.1]
  exact source.2.1

abbrev MarkedTowerFullWAssertionQuery (F G K V : Type) :=
  (size marks : Nat) → Bool → (depth : Nat) → MarkedTowerFullContext F G K V → Prop

/-- The query itself is checked BEFORE empty-child and label-factor pruning;
    following sibling checks use the actual returned cache, not a reset cache. -/
noncomputable def MarkedTowerFullWChildrenAssertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (depth : Nat) : List (Nat×Bool) → Nat → Nat → Nat → (Fin depth → Nat) → Int →
      MarkedTowerFullContext F G K V → Prop
  | [],_,_,_,_,_,_ => True
  | input::inputs,size,proper,free,acc,weight,cache =>
    MarkedTowerFullVisitAssertions
      (fun childSize => markedTowerFullFlatMap (fun childMarks =>
        markedTowerFullFlatMap (fun childEntry =>
          markedTowerFullBind (query childSize childMarks childEntry (depth+1)) (fun sub =>
            markedTowerFullFlatMap (fun entry => markedTowerFullWChildrenRec query depth inputs
              (size-childSize) (proper-childMarks) (free-(childSize-childMarks))
              (fun j => acc j+entry.1 j) (weight*entry.2))
              (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input sub)))
          boolListing.elements) (List.range' 1 (min proper childSize)))
      (fun childSize => MarkedTowerFullVisitAssertions
        (fun childMarks => markedTowerFullFlatMap (fun childEntry =>
          markedTowerFullBind (query childSize childMarks childEntry (depth+1)) (fun sub =>
            markedTowerFullFlatMap (fun entry => markedTowerFullWChildrenRec query depth inputs
              (size-childSize) (proper-childMarks) (free-(childSize-childMarks))
              (fun j => acc j+entry.1 j) (weight*entry.2))
              (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input sub)))
          boolListing.elements)
        (fun childMarks => MarkedTowerFullVisitAssertions
          (fun childEntry => markedTowerFullBind (query childSize childMarks childEntry (depth+1)) (fun sub =>
            markedTowerFullFlatMap (fun entry => markedTowerFullWChildrenRec query depth inputs
              (size-childSize) (proper-childMarks) (free-(childSize-childMarks))
              (fun j => acc j+entry.1 j) (weight*entry.2))
              (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input sub)))
          (fun childEntry current =>
            assertQuery childSize childMarks childEntry (depth+1) current ∧
            let called := query childSize childMarks childEntry (depth+1) current
            MarkedTowerFullVisitAssertions
              (fun entry => markedTowerFullWChildrenRec query depth inputs
                (size-childSize) (proper-childMarks) (free-(childSize-childMarks))
                (fun j => acc j+entry.1 j) (weight*entry.2))
              (fun entry => MarkedTowerFullWChildrenAssertions query assertQuery depth inputs
                (size-childSize) (proper-childMarks) (free-(childSize-childMarks))
                (fun j => acc j+entry.1 j) (weight*entry.2))
              (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input called.1)
              called.2)
          boolListing.elements)
        (List.range' 1 (min proper childSize)))
      (List.range' 2 (size-1)) cache

theorem marked_tower_full_children_ENTIRE_nested_assertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (parent depth : Nat)
    (callback : ∀ child,child<parent → ∀ marks em d,0<d → ∀ cache,
      MarkedTowerFullCacheModels cache → assertQuery child marks em d cache ∧
        MarkedTowerFullCacheModels (query child marks em d cache).2)
    (inputs : List (Nat×Bool)) (remaining proper free : Nat) (small : remaining<parent)
    (acc : Fin depth → Nat) (weight : Int)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullWChildrenAssertions query assertQuery depth inputs remaining proper free acc weight cache ∧
      MarkedTowerFullCacheModels (markedTowerFullWChildrenRec query depth inputs remaining proper free acc weight cache).2 := by
  induction inputs generalizing remaining proper free acc weight cache with
  | nil => exact ⟨trivial,models⟩
  | cons input inputs ih =>
    simp only [MarkedTowerFullWChildrenAssertions,markedTowerFullWChildrenRec]
    apply marked_tower_full_visit_ENTIRE_actual_assertions
    · intro childSize member current currentModels
      have smaller := marked_tower_native_ENTIRE_traversed_child_physical_size_smaller parent remaining childSize small member
      apply marked_tower_full_visit_ENTIRE_actual_assertions
      · intro childMarks _ next nextModels
        apply marked_tower_full_visit_ENTIRE_actual_assertions
        · intro childEntry _ before beforeModels
          have head := callback childSize smaller childMarks childEntry (depth+1) (by omega) before beforeModels
          have rest := marked_tower_full_visit_ENTIRE_actual_assertions
            (fun entry => markedTowerFullWChildrenRec query depth inputs (remaining-childSize)
              (proper-childMarks) (free-(childSize-childMarks)) (fun j => acc j+entry.1 j) (weight*entry.2))
            (fun entry => MarkedTowerFullWChildrenAssertions query assertQuery depth inputs (remaining-childSize)
              (proper-childMarks) (free-(childSize-childMarks)) (fun j => acc j+entry.1 j) (weight*entry.2))
            (markedTowerNativeChildOptionsFromTable (childSize,childMarks,childEntry) free proper depth input
              (query childSize childMarks childEntry (depth+1) before).1)
            (fun entry _ current currentModels => ih _ _ _ (by omega) _ _ current currentModels)
            _ head.2
          exact ⟨⟨head.1,rest.1⟩,rest.2⟩
        · exact nextModels
      · exact currentModels
    · exact models

-- Further adjacent execution assertions.

theorem marked_tower_full_M_ENTIRE_actual_assertions (size mu chi : Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFFLevelQueryAssertions (.reduced size mu chi) cache.ff ∧
      MarkedTowerFullCacheModels (markedTowerFullMQuery size mu chi cache).2 := by
  have assertions := (marked_tower_FF_query_assertions_ENTIRE_simulation (.reduced size mu chi) cache.ff).mpr
    (marked_tower_source_level_query_ENTIRE_dictionary (.reduced size mu chi)
      (markedTowerFFContextView cache.ff) models.1).2.2
  have sim := marked_tower_FF_M_ENTIRE_simulation size mu chi cache.ff
  have modeled := marked_tower_source_M_cached_ENTIRE_dictionary size mu chi
    (markedTowerFFContextView cache.ff) models.1
  refine ⟨assertions,?_,models.2⟩
  change MarkedTowerLevelSourceCacheModels (markedTowerFFContextView (markedTowerFFMCached size mu chi cache.ff).2)
  rw [sim.2.1]
  exact modeled.2

/-- Checks inside the literal temporary group, retaining the warm M update
    even when the following label factor or complete M table is empty. -/
noncomputable def MarkedTowerFullWTmpAssertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  if MarkedTowerNativeWGroupRejected size marks em sigma sing j then True else
  MarkedTowerFFLevelQueryAssertions (.reduced (sing+sigma+j+1) sigma j) cache.ff ∧
    let called := markedTowerFullMQuery (sing+sigma+j+1) sigma j cache
    if markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then True else
      MarkedTowerFullVisitAssertions (markedTowerFullWMItem query size marks em sigma sing depth)
        (fun entry => MarkedTowerFullWChildrenAssertions query assertQuery depth entry.1.2
          (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
          (fun _ => 0) 1) called.1 called.2

theorem marked_tower_full_W_tmp_ENTIRE_nested_assertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (size marks : Nat) (em : Bool) (positive : 0<size)
    (callback : ∀ child,child<size → ∀ marks em d,0<d → ∀ cache,
      MarkedTowerFullCacheModels cache → assertQuery child marks em d cache ∧
        MarkedTowerFullCacheModels (query child marks em d cache).2)
    (sigma sing j depth : Nat) (cache : MarkedTowerFullContext F G K V)
    (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullWTmpAssertions query assertQuery size marks em sigma sing j depth cache ∧
      MarkedTowerFullCacheModels (markedTowerFullWTmp query size marks em sigma sing j depth cache).2 := by
  unfold MarkedTowerFullWTmpAssertions markedTowerFullWTmp
  split
  · exact ⟨trivial,models⟩
  · have queried := marked_tower_full_M_ENTIRE_actual_assertions (sing+sigma+j+1) sigma j cache models
    dsimp only [markedTowerFullBind]
    split
    · exact ⟨⟨queried.1,trivial⟩,queried.2⟩
    · have visited := marked_tower_full_visit_ENTIRE_actual_assertions
        (markedTowerFullWMItem query size marks em sigma sing depth)
        (fun entry => MarkedTowerFullWChildrenAssertions query assertQuery depth entry.1.2
          (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (fun _ => 0) 1)
        (markedTowerFullMQuery (sing+sigma+j+1) sigma j cache).1
        (by
          intro entry _ current currentModels
          exact marked_tower_full_children_ENTIRE_nested_assertions query assertQuery size depth callback
            entry.1.2 _ _ _ (by omega) _ _ current currentModels)
        _ queried.2
      exact ⟨⟨queried.1,visited.1⟩,visited.2⟩

/-- The rows are exactly those actually divided by the full two-dictionary
    temporary execution, with no independently reconstructed table. -/
theorem marked_tower_full_W_tmp_ENTIRE_every_actual_row_assertion
    (size marks : Nat) (em : Bool)
    (validState : bitValue em≤marks ∧ marks+bitValue (!em)≤size)
    (fuel : Nat) (enough : size≤fuel) (sigma sing j depth : Nat)
    (sigmaBound : sigma<marks-bitValue em+1) (arityBound : j<marks-bitValue em+1)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    ∀ row∈(markedTowerFullWTmp (markedTowerFullWFuel fuel) size marks em sigma sing j (depth+1) cache).1,
      row.2%(Factorial j : Int)=0 := by
  have full := marked_tower_full_W_tmp_ENTIRE_simulation (markedTowerFullWFuel fuel)
    (markedTowerContextWFuel fuel) (fun s m e d => marked_tower_full_W_fuel_ENTIRE_simulation fuel s m e d)
    size marks em sigma sing j (depth+1) cache
  have context := marked_tower_context_W_tmp_ENTIRE_simulation (markedTowerContextWFuel fuel)
    (markedTowerSourceWFuel fuel) (fun s m e d => marked_tower_context_W_fuel_ENTIRE_simulation fuel s m e d)
    size marks em sigma sing j (depth+1) (markedTowerFullContextView cache)
  rw [full.1,context.1]
  exact marked_tower_source_W_tmp_ENTIRE_every_actual_row_assertion size marks em validState fuel enough
    sigma sing j depth sigmaBound arityBound (markedTowerFullRecursiveView cache) models

noncomputable def MarkedTowerFullWGroupAssertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  MarkedTowerFullWTmpAssertions query assertQuery size marks em sigma sing j depth cache ∧
    ∀ row∈(markedTowerFullWTmp query size marks em sigma sing j depth cache).1,
      row.2%(Factorial j : Int)=0

noncomputable def MarkedTowerFullWOutAssertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    MarkedTowerFullVisitAssertions
      (fun sigma => markedTowerFullFlatMap (fun j =>
        markedTowerFullFlatMap (fun sing => markedTowerFullWDividedGroup query size marks em sigma sing j depth)
          (List.range size)) (List.range (marks-bitValue em+1)))
      (fun sigma => MarkedTowerFullVisitAssertions
        (fun j => markedTowerFullFlatMap (fun sing => markedTowerFullWDividedGroup query size marks em sigma sing j depth)
          (List.range size))
        (fun j => MarkedTowerFullVisitAssertions
          (fun sing => markedTowerFullWDividedGroup query size marks em sigma sing j depth)
          (fun sing => MarkedTowerFullWGroupAssertions query assertQuery size marks em sigma sing j depth)
          (List.range size)) (List.range (marks-bitValue em+1)))
      (List.range (marks-bitValue em+1)) cache
  else True

theorem marked_tower_full_W_out_ENTIRE_nested_assertions
    (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (fuel size marks : Nat) (em : Bool) (enough : size≤fuel) (depth : Nat)
    (callback : ∀ child,child<size → ∀ marks em d,0<d → ∀ cache,
      MarkedTowerFullCacheModels cache → assertQuery child marks em d cache ∧
        MarkedTowerFullCacheModels (markedTowerFullWFuel fuel child marks em d cache).2)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullWOutAssertions (markedTowerFullWFuel fuel) assertQuery size marks em (depth+1) cache ∧
      MarkedTowerFullCacheModels (markedTowerFullWOut (markedTowerFullWFuel fuel) size marks em (depth+1) cache).2 := by
  unfold MarkedTowerFullWOutAssertions markedTowerFullWOut
  split
  · rename_i validState
    have positive : 0<size := by
      cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState <;> omega
    dsimp only [markedTowerFullBind]
    apply marked_tower_full_visit_ENTIRE_actual_assertions
    · intro sigma sigmaMember current currentModels
      apply marked_tower_full_visit_ENTIRE_actual_assertions
      · intro j jMember next nextModels
        apply marked_tower_full_visit_ENTIRE_actual_assertions
        · intro sing _ before beforeModels
          have inside := marked_tower_full_W_tmp_ENTIRE_nested_assertions
            (markedTowerFullWFuel fuel) assertQuery size marks em positive callback sigma sing j (depth+1) before beforeModels
          exact ⟨⟨inside.1,marked_tower_full_W_tmp_ENTIRE_every_actual_row_assertion size marks em validState fuel enough
            sigma sing j depth (List.mem_range.mp sigmaMember) (List.mem_range.mp jMember) before beforeModels⟩,inside.2⟩
        · exact nextModels
      · exact currentModels
    · exact models
  · exact ⟨trivial,models⟩

/-- Only checks executed on a cache MISS occur in the trace. Every descendant
    uses the precise remaining fuel and actual returned FF/TT cache. -/
noncomputable def MarkedTowerFullWFuelAssertions : Nat → MarkedTowerFullWAssertionQuery F G K V
  | 0,_,_,_,_,_ => True
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerContextFindW (size,marks,em,depth) cache.tt with
    | some _ => True
    | none => MarkedTowerFullWOutAssertions (markedTowerFullWFuel fuel)
        (MarkedTowerFullWFuelAssertions fuel) size marks em depth cache

theorem marked_tower_full_W_fuel_ENTIRE_recursive_actual_assertions
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positiveDepth : 0<depth) (enough : size<fuel)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullWFuelAssertions fuel size marks em depth cache ∧
      MarkedTowerFullCacheModels (markedTowerFullWFuel fuel size marks em depth cache).2 := by
  refine ⟨?_,marked_tower_full_W_fuel_ENTIRE_models fuel size marks em depth enough cache models⟩
  induction fuel generalizing size marks em depth cache with
  | zero => omega
  | succ fuel ih =>
    cases found : markedTowerContextFindW (size,marks,em,depth) cache.tt with
    | some table => simp only [MarkedTowerFullWFuelAssertions,found]
    | none =>
      simp only [MarkedTowerFullWFuelAssertions,found]
      cases depth with
      | zero => omega
      | succ depth =>
        exact (marked_tower_full_W_out_ENTIRE_nested_assertions
          (MarkedTowerFullWFuelAssertions fuel) fuel size marks em (by omega) depth
          (fun child smaller childMarks childEntry childDepth positive current currentModels =>
            ⟨ih child childMarks childEntry childDepth positive (by omega) current currentModels,
              marked_tower_full_W_fuel_ENTIRE_models fuel child childMarks childEntry childDepth (by omega) current currentModels⟩)
          cache models).1

noncomputable def MarkedTowerFullWAssertions (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  MarkedTowerFullWFuelAssertions (size+1) size marks em depth cache

theorem marked_tower_full_W_ENTIRE_recursive_actual_assertions
    (size marks : Nat) (em : Bool) (depth : Nat) (positiveDepth : 0<depth)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullWAssertions size marks em depth cache ∧
      MarkedTowerFullCacheModels (markedTowerFullW size marks em depth cache).2 :=
  marked_tower_full_W_fuel_ENTIRE_recursive_actual_assertions (size+1) size marks em depth positiveDepth (by omega) cache models

theorem marked_tower_full_R_ENTIRE_actual_assertions (size mu chi : Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFFLevelQueryAssertions (.root size mu chi) cache.ff ∧
      MarkedTowerFullCacheModels {cache with ff:=(markedTowerFFRCached size mu chi cache.ff).2} := by
  have assertions := (marked_tower_FF_query_assertions_ENTIRE_simulation (.root size mu chi) cache.ff).mpr
    (marked_tower_source_level_query_ENTIRE_dictionary (.root size mu chi)
      (markedTowerFFContextView cache.ff) models.1).2.2
  have sim := marked_tower_FF_R_ENTIRE_simulation size mu chi cache.ff
  have modeled := marked_tower_source_R_cached_ENTIRE_dictionary size mu chi
    (markedTowerFFContextView cache.ff) models.1
  refine ⟨assertions,?_,models.2⟩
  change MarkedTowerLevelSourceCacheModels (markedTowerFFContextView (markedTowerFFRCached size mu chi cache.ff).2)
  rw [sim.2.1]
  exact modeled.2

/-- All actual recursive W calls and their nested M/W assertions in the
    original R-table visit order; no cache is reset between R entries. -/
noncomputable def MarkedTowerFullRootTraversalAssertions (parent remaining proper free : Nat) :
    FiniteWeightedTable (List Nat) → MarkedTowerFullContext F G K V → Prop
  | [],_ => True
  | entry::entries,cache =>
    MarkedTowerFullWChildrenAssertions markedTowerFullW MarkedTowerFullWAssertions 0
      (entry.1.map (fun t => (t,false))) remaining proper free (fun _ => 0) 1 cache ∧
    MarkedTowerFullRootTraversalAssertions parent remaining proper free entries
      (markedTowerFullWChildrenDictionary markedTowerFullW 0
        (entry.1.map (fun t => (t,false))) remaining proper free cache).2

theorem marked_tower_full_root_traversal_ENTIRE_nested_assertions (parent remaining proper free : Nat)
    (entries : FiniteWeightedTable (List Nat))
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullRootTraversalAssertions parent remaining proper free entries cache ∧
      MarkedTowerFullCacheModels (markedTowerFullRecursiveRootRTraversal parent remaining proper free entries cache).2 := by
  induction entries generalizing cache with
  | nil => exact ⟨trivial,models⟩
  | cons entry entries ih =>
    have children := marked_tower_full_children_ENTIRE_nested_assertions
      markedTowerFullW MarkedTowerFullWAssertions (remaining+1) 0
      (fun child _ childMarks childEntry childDepth positive current currentModels =>
        marked_tower_full_W_ENTIRE_recursive_actual_assertions child childMarks childEntry childDepth positive current currentModels)
      (entry.1.map (fun t => (t,false))) remaining proper free (by omega) (fun _ => 0) 1 cache models
    have rest := ih (markedTowerFullWChildrenDictionary markedTowerFullW 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache).2 children.2
    exact ⟨⟨children.1,rest.1⟩,rest.2⟩

/-- The rejected groups execute no queries. Every accepted group's R query is
    checked before the empty-table/zero-factor branches, followed by actual W. -/
noncomputable def MarkedTowerFullRootGroupNestedAssertions (plain proper sigma sing j : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  if proper-sigma<j ∨ plain+proper-sigma-sing<2*j then True else
    MarkedTowerFFLevelQueryAssertions (.root (sing+sigma+j) sigma j) cache.ff ∧
    let root := markedTowerFFRCached (sing+sigma+j) sigma j cache.ff
    if root.1=[] then True else
    if Binomial plain sing*Binomial proper sigma=0 then True else
      MarkedTowerFullRootTraversalAssertions (plain+proper+1) (plain+proper-sigma-sing)
        (proper-sigma) (plain-sing) root.1 {cache with ff:=root.2}

theorem marked_tower_full_root_group_ENTIRE_nested_assertions (plain proper sigma sing j : Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullRootGroupNestedAssertions plain proper sigma sing j cache ∧
      MarkedTowerFullCacheModels (markedTowerFullLiteralRootGroup plain proper sigma sing j cache).2 := by
  unfold MarkedTowerFullRootGroupNestedAssertions markedTowerFullLiteralRootGroup
  split
  · exact ⟨trivial,models⟩
  · have root := marked_tower_full_R_ENTIRE_actual_assertions (sing+sigma+j) sigma j cache models
    dsimp only
    split
    · exact ⟨⟨root.1,trivial⟩,root.2⟩
    · split
      · exact ⟨⟨root.1,trivial⟩,root.2⟩
      · have children := marked_tower_full_root_traversal_ENTIRE_nested_assertions
          (plain+proper+1) (plain+proper-sigma-sing) (proper-sigma) (plain-sing)
          (markedTowerFFRCached (sing+sigma+j) sigma j cache.ff).1
          {cache with ff:=(markedTowerFFRCached (sing+sigma+j) sigma j cache.ff).2} root.2
        exact ⟨⟨root.1,children.1⟩,children.2⟩

noncomputable def MarkedTowerFullRootGroupsNestedAssertions (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerFullContext F G K V → Prop
  | [],_ => True
  | group::groups,cache =>
    MarkedTowerFullRootGroupNestedAssertions plain proper group.1 group.2.2 group.2.1 cache ∧
    MarkedTowerFullRootGroupsNestedAssertions plain proper groups
      (markedTowerFullLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache).2

theorem marked_tower_full_root_groups_ENTIRE_nested_assertions (plain proper : Nat)
    (groups : List (Nat×Nat×Nat))
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullRootGroupsNestedAssertions plain proper groups cache ∧
      MarkedTowerFullCacheModels (markedTowerFullLiteralRootGroupRun plain proper groups cache).2 := by
  induction groups generalizing cache with
  | nil => exact ⟨trivial,models⟩
  | cons group groups ih =>
    have head := marked_tower_full_root_group_ENTIRE_nested_assertions plain proper group.1 group.2.2 group.2.1 cache models
    have rest := ih (markedTowerFullLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache).2 head.2
    exact ⟨⟨head.1,rest.1⟩,rest.2⟩

/-- Scope: all recursive W row quotients and R/M wrapper permutations.
    The internal FF raw-DFS quotient assertions are a separate remaining clause. -/
noncomputable def MarkedTowerFullRootNestedAssertions (plain proper : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  MarkedTowerFullRootGroupsNestedAssertions plain proper (markedTowerSourceLiteralRootGroups plain proper)
    (markedTowerFullRawFlatRootCensus plain proper cache).2

theorem marked_tower_full_root_ENTIRE_nested_assertions (plain proper : Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullRootNestedAssertions plain proper cache := by
  have full := marked_tower_full_raw_flat_ENTIRE_simulation plain proper cache
  have context := marked_tower_context_raw_flat_ENTIRE_simulation plain proper (markedTowerFullContextView cache)
  have flat := marked_tower_source_raw_flat_root_ENTIRE_execution plain proper (markedTowerFullRecursiveView cache) models
  have after : MarkedTowerFullCacheModels (markedTowerFullRawFlatRootCensus plain proper cache).2 := by
    change MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView _)
    rw [full.2.1,context.2.1]
    exact flat.2.1
  exact (marked_tower_full_root_groups_ENTIRE_nested_assertions plain proper _ _ after).1

/-- The ENTIRE original physical census, both complete dictionaries, every
    foreign entry, actual root divisions AND every nested W/wrapper assertion. -/
theorem marked_tower_full_root_ENTIRE_original_recursive_execution_assertions
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerFullLiteralRootCensus plain proper cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerFullCacheModels run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView run.2.tt=markedTowerContextForeignView cache.tt ∧
      MarkedTowerFullRootParentAssertions plain proper (markedTowerSourceLiteralRootGroups plain proper)
        (markedTowerFullRawFlatRootCensus plain proper cache).2 ∧
      MarkedTowerFullRootNestedAssertions plain proper cache := by
  have original := marked_tower_full_root_ENTIRE_original_execution_assertions vertices header marks cache models
  exact ⟨original.1,original.2.1,original.2.2.1,original.2.2.2.1,original.2.2.2.2.1,
    original.2.2.2.2.2,marked_tower_full_root_ENTIRE_nested_assertions _ _ cache models⟩

/-- Every requested selfcore order checks descendants at the state left by
    the previous complete order, retaining the genuine full request schedule. -/
noncomputable def MarkedTowerFullSelfcoreRequestsAssertions :
    List Nat → MarkedTowerFullContext F G K V → Prop
  | [],_ => True
  | n::orders,cache => MarkedTowerFullRootNestedAssertions (n-2) 1 cache ∧
      MarkedTowerFullSelfcoreRequestsAssertions orders (markedTowerFullLiteralRootCensus (n-2) 1 cache).2

theorem marked_tower_full_selfcore_ENTIRE_requests_nested_assertions (orders : List Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullSelfcoreRequestsAssertions orders cache := by
  induction orders generalizing cache with
  | nil => trivial
  | cons n orders ih =>
    have head := marked_tower_full_root_ENTIRE_execution (n-2) 1 cache models
    exact ⟨marked_tower_full_root_ENTIRE_nested_assertions (n-2) 1 cache models,ih _ head.2.1⟩

noncomputable def MarkedTowerFullSelfcoreIntegerAssertions (nmax : Int)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  if nmax<2 then True else
    MarkedTowerFullSelfcoreRequestsAssertions (List.range' 2 (nmax.toNat-1)) cache

theorem marked_tower_full_selfcore_ENTIRE_inclusive_nested_assertions (nmax : Int)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullSelfcoreIntegerAssertions nmax cache := by
  unfold MarkedTowerFullSelfcoreIntegerAssertions
  split
  · trivial
  · exact marked_tower_full_selfcore_ENTIRE_requests_nested_assertions _ cache models

/-- The entire complete-selector selfcore slice, both runtime dictionaries,
    all foreign entries and EVERY actually visited nested W/wrapper assertion. -/
theorem marked_tower_full_selfcore_ENTIRE_complete_selector_recursive_assertions
    {Other : Type} (nmax : Int) (cache : MarkedTowerFullContext F G K V)
    (models : MarkedTowerFullCacheModels cache)
    (state : ValidHeaderCompleteSelectorState Other) (valid : ValidHeaderCompleteSelectorModels state) :
    let root := markedTowerFullSelfcoreIntegerSequence nmax cache
    ∃ values updated,validHeaderCompleteSelector "labeled_reducible_selfcores" nmax state=
      some (.ok (values,updated)) ∧
      values=root.1.map (fun n : Nat => (n : Int)) ∧
      ValidHeaderCompleteSelectorModels updated ∧
      updated.elections=state.elections ∧ updated.strong=state.strong ∧
      MarkedTowerFullCacheModels root.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView root.2.tt ∧
      markedTowerFFForeignView root.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView root.2.tt=markedTowerContextForeignView cache.tt ∧
      MarkedTowerFullSelfcoreIntegerAssertions nmax cache := by
  obtain ⟨values,updated,run,agree,updatedModels,elections,strong,rootModels,subset,ff,tt⟩ :=
    marked_tower_full_selfcore_ENTIRE_complete_selector_execution nmax cache models state valid
  exact ⟨values,updated,run,agree,updatedModels,elections,strong,rootModels,subset,ff,tt,
    marked_tower_full_selfcore_ENTIRE_inclusive_nested_assertions nmax cache models⟩

end FullNestedAssertions
end ReducibleFlow.Formal

-- FR531: every actual raw FF stratum/descendant assertion joined to the full native selfcore execution.

namespace ReducibleFlow.Formal
open Classical

/-- The literal numeric accumulator immediately before the source J! division. -/
noncomputable def markedTowerLevelNumericRawTmp {Cache : Type}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey×Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat×Nat×Bool)×Cache)
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : Cache) :
    FiniteWeightedTable MarkedTowerLevelLiteralParentKey×Cache :=
  let run := markedTowerLevelCachedDFS slotQuery assemblyQuery c size mu chi
    (size-mu-chi-bitValue present) present none [] [] cache
  (weightedTableCompact (run.1.flatMap (fun leaf => weightedTableScale
    (((Factorial c / markedTowerLevelLiteralCounterFactor leaf.1)*
      markedTowerLevelLiteralWordLabelProduct mu chi (size-mu-chi-bitValue present) present leaf.1 : Nat) : Int) leaf.2)),run.2)

/-- The actual pre-division accumulator is a dictionary. -/
theorem marked_tower_level_numeric_tmp_ENTIRE_unique {Cache : Type}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey×Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat×Nat×Bool)×Cache)
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : Cache) :
    (((markedTowerLevelNumericRawTmp slotQuery assemblyQuery size mu chi present c cache).1).map Prod.fst).Nodup :=
  marked_tower_source_table_compact_ENTIRE_unique _

section NumericRawAssertions
variable {Cache : Type} (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey×Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat×Nat×Bool)×Cache)
    (size mu chi : Nat) (present : Bool)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<size → ∀ cache,models cache →
      (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
        weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
      ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧ models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows remaining flag cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows remaining flag cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) remaining flag) observe) ∧
      models (assemblyQuery rows remaining flag cache).2)

include slotCorrect assemblyCorrect in
/-- ALL valid numeric budgets, ALL strata and ALL signed raw keys. The exact
    divmod is derived from the original physical graph census. -/
theorem marked_tower_level_numeric_tmp_ENTIRE_original_divmod
    (guard : mu+chi+bitValue present≤size) (c : Nat) (cache : Cache) (valid : models cache) :
    (∀ key,let value := weightedTableLookup (markedTowerLevelNumericRawTmp slotQuery assemblyQuery size mu chi present c cache).1 key
      0≤value ∧ value.toNat % Factorial c=0) ∧
    models (markedTowerLevelNumericRawStratum slotQuery assemblyQuery size mu chi present c cache).2 := by
  let listing := levelNumericInputListing size mu chi present
  let colors := levelNumericInputColorSpec size mu chi present
  have n := level_numeric_input_parent_size size mu chi present guard
  have m := level_numeric_input_mark_count size mu chi present
  have k := level_numeric_input_child_count size mu chi present
  have r := level_numeric_input_return_flag size mu chi present
  have f := level_marked_input_filler_budget listing colors
  have slots : ∀ signature,0<signature.size → signature.size-1<listing.elements.length-1 →
      ∀ cache,models cache →
      (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
        weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
      ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧ models (slotQuery signature cache).2 := by
    simpa only [listing,n] using slotCorrect
  have same : markedTowerLevelNumericRawTmp slotQuery assemblyQuery size mu chi present c cache=
      markedTowerLevelCachedRawStratumTable
        (h := levelNumericInputEntry size mu chi present) (marks := LevelNumericInputMark)
        (children := LevelNumericInputChild) (ret := levelNumericInputReturn size mu chi present)
        listing slotQuery assemblyQuery c cache := by
    simp only [markedTowerLevelNumericRawTmp,markedTowerLevelCachedRawStratumTable,
      markedTowerLevelRawLeafMultiplier,f,listing,n,m,k,r]
  refine ⟨?_,?_⟩
  · intro key
    rw [same]
    exact marked_tower_level_cached_raw_stratum_table_ENTIRE_exact_divmod listing colors models
      slotQuery assemblyQuery slots assemblyCorrect key c cache valid
  · change models (markedTowerLevelNumericRawTmp slotQuery assemblyQuery size mu chi present c cache).2
    rw [same]
    exact (marked_tower_level_cached_raw_stratum_table_ENTIRE_lookup listing colors models
      slotQuery assemblyQuery slots assemblyCorrect (0,false,[],0) c cache valid).2
end NumericRawAssertions

/-- Each visit uses exactly the cache returned by its actual preceding sibling. -/
noncomputable def MarkedTowerLevelVisitAssertions {Cache I A : Type}
    (branch : I → Cache → List A×Cache) (checks : I → Cache → Prop) : List I → Cache → Prop
  | [],_ => True
  | first::rest,cache => checks first cache ∧
      MarkedTowerLevelVisitAssertions branch checks rest (branch first cache).2

theorem marked_tower_level_visit_ENTIRE_actual_assertions {Cache I A : Type}
    (models : Cache → Prop) (branch : I → Cache → List A×Cache) (checks : I → Cache → Prop)
    (rows : List I)
    (valid : ∀ i∈rows,∀ cache,models cache → checks i cache ∧ models (branch i cache).2)
    (cache : Cache) (modeled : models cache) :
    MarkedTowerLevelVisitAssertions branch checks rows cache ∧
      models (markedTowerLevelStateFlatMap branch rows cache).2 := by
  induction rows generalizing cache with
  | nil => exact ⟨trivial,modeled⟩
  | cons first rest ih =>
    have head := valid first List.mem_cons_self cache modeled
    have tail := ih (fun i member => valid i (List.mem_cons_of_mem _ member)) _ head.2
    exact ⟨⟨head.1,tail.1⟩,tail.2⟩

/-- The mapped-slot check occurs even when its returned table is empty. -/
noncomputable def MarkedTowerLevelDFSAssertions {Cache : Type}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey×Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat×Nat×Bool)×Cache)
    (slotChecks : LevelSlotSignature → Cache → Prop) :
    Nat → Nat → Nat → Nat → Nat → Bool → Option LevelSlotSignature →
      List LevelSlotSignature → List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey) → Cache → Prop
  | 0,_,_,_,_,_,_,_,_,_ => True
  | left+1,size,mu,chi,phi,present,previous,rows,slots,cache =>
    MarkedTowerLevelVisitAssertions
      (fun signature current =>
        let queried := slotQuery signature current
        if queried.1=[] then ([],queried.2) else
          markedTowerLevelCachedDFS slotQuery assemblyQuery left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (rows++[signature]) (slots++[queried.1]) queried.2)
      (fun signature current => slotChecks signature current ∧
        let queried := slotQuery signature current
        if queried.1=[] then True else
          MarkedTowerLevelDFSAssertions slotQuery assemblyQuery slotChecks left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (rows++[signature]) (slots++[queried.1]) queried.2)
      (markedTowerLevelLiteralSourceSteps size mu chi phi present previous) cache

theorem marked_tower_level_DFS_ENTIRE_recursive_actual_assertions {Cache : Type}
    (models : Cache → Prop) (bound : Nat)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey×Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat×Nat×Bool)×Cache)
    (slotChecks : LevelSlotSignature → Cache → Prop)
    (slotValid : ∀ signature,0<signature.size → signature.size-1<bound → ∀ cache,models cache →
      slotChecks signature cache ∧ models (slotQuery signature cache).2)
    (assemblyValid : ∀ rows size present cache,models cache → models (assemblyQuery rows size present cache).2)
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (rows : List LevelSlotSignature) (slots : List (FiniteWeightedTable MarkedTowerLevelMappedSlotKey))
    (bounded : size≤bound) (cache : Cache) (valid : models cache) :
    MarkedTowerLevelDFSAssertions slotQuery assemblyQuery slotChecks left size mu chi phi present previous rows slots cache ∧
    models (markedTowerLevelCachedDFS slotQuery assemblyQuery left size mu chi phi present previous rows slots cache).2 := by
  induction left generalizing size mu chi phi present previous rows slots cache with
  | zero =>
    refine ⟨trivial,?_⟩
    unfold markedTowerLevelCachedDFS
    split
    · exact assemblyValid rows size present cache valid
    · exact valid
  | succ left ih =>
    refine marked_tower_level_visit_ENTIRE_actual_assertions models _ _ _ ?_ cache valid
    intro signature member current currentValid
    have step := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp
      (List.mem_filter.mp member).1
    have query := slotValid signature step.1 (by omega) current currentValid
    dsimp only
    split
    · exact ⟨⟨query.1,trivial⟩,query.2⟩
    · have next := ih (size-signature.size) (mu-signature.markCount) (chi-signature.childCount)
        (phi-levelSlotSignatureFiller signature) (markedTowerLevelRemainingReturn present signature.absorbed)
        (some signature) (rows++[signature]) (slots++[(slotQuery signature current).1])
        (by omega) (slotQuery signature current).2 query.2
      exact ⟨⟨query.1,next.1⟩,next.2⟩

noncomputable def MarkedTowerLevelNumericStratumAssertions {Cache : Type}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey×Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat×Nat×Bool)×Cache)
    (slotChecks : LevelSlotSignature → Cache → Prop)
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : Cache) : Prop :=
  MarkedTowerLevelDFSAssertions slotQuery assemblyQuery slotChecks c size mu chi
    (size-mu-chi-bitValue present) present none [] [] cache ∧
  (∀ key,let value := weightedTableLookup (markedTowerLevelNumericRawTmp slotQuery assemblyQuery size mu chi present c cache).1 key
    0≤value ∧ value.toNat % Factorial c=0) ∧
  ∀ row∈(markedTowerLevelNumericRawTmp slotQuery assemblyQuery size mu chi present c cache).1,
    0≤row.2 ∧ row.2.toNat % Factorial c=0

noncomputable def MarkedTowerLevelNumericMissAssertions {Cache : Type}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey×Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat×Nat×Bool)×Cache)
    (slotChecks : LevelSlotSignature → Cache → Prop)
    (size mu chi : Nat) (present : Bool) (cache : Cache) : Prop :=
  if mu+chi+bitValue present≤size then
    MarkedTowerLevelVisitAssertions
      (fun c : Fin (size+1) => markedTowerLevelNumericRawStratum slotQuery assemblyQuery size mu chi present c.val)
      (fun c => MarkedTowerLevelNumericStratumAssertions slotQuery assemblyQuery slotChecks size mu chi present c.val)
      (finListing (size+1)).elements cache
  else True

theorem marked_tower_level_numeric_miss_ENTIRE_recursive_actual_assertions {Cache : Type}
    (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerLevelMappedSlotKey×Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache → FiniteWeightedTable (Nat×Nat×Bool)×Cache)
    (slotChecks : LevelSlotSignature → Cache → Prop)
    (size mu chi : Nat) (present : Bool)
    (slotValid : ∀ signature,0<signature.size → signature.size-1<size → ∀ cache,models cache →
      slotChecks signature cache ∧
      (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
        weightedTableObservation (markedTowerLevelMappedSlot signature) observe) ∧
      ((slotQuery signature cache).1=[] ↔ markedTowerLevelMappedSlot signature=[]) ∧ models (slotQuery signature cache).2)
    (assemblyValid : ∀ rows remaining flag cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows remaining flag cache).1 observe=
        weightedTableObservation (markedTowerLevelLiteralAssemblyTable
          (markedTowerLevelLiteralWordArray rows.length rows) remaining flag) observe) ∧
      models (assemblyQuery rows remaining flag cache).2)
    (cache : Cache) (valid : models cache) :
    MarkedTowerLevelNumericMissAssertions slotQuery assemblyQuery slotChecks size mu chi present cache ∧
      models (markedTowerLevelNumericRawMiss slotQuery assemblyQuery size mu chi present cache).2 := by
  unfold MarkedTowerLevelNumericMissAssertions markedTowerLevelNumericRawMiss
  split
  · rename_i guard
    refine marked_tower_level_visit_ENTIRE_actual_assertions models _ _ _ ?_ cache valid
    intro c _ current currentValid
    have dfs := marked_tower_level_DFS_ENTIRE_recursive_actual_assertions models size slotQuery assemblyQuery slotChecks
      (fun signature positive small current modeled =>
        ⟨(slotValid signature positive small current modeled).1,(slotValid signature positive small current modeled).2.2.2⟩)
      (fun rows remaining flag current modeled => (assemblyValid rows remaining flag current modeled).2)
      c.val size mu chi (size-mu-chi-bitValue present) present none [] [] (Nat.le_refl _) current currentValid
    have tmp := marked_tower_level_numeric_tmp_ENTIRE_original_divmod models slotQuery assemblyQuery size mu chi present
      (fun signature positive small current modeled => (slotValid signature positive small current modeled).2)
      assemblyValid guard c.val current currentValid
    refine ⟨⟨dfs.1,tmp.1,?_⟩,tmp.2⟩
    intro row member
    have lookup := marked_tower_source_table_ENTIRE_entry_lookup _
      (marked_tower_level_numeric_tmp_ENTIRE_unique slotQuery assemblyQuery size mu chi present c.val current) row member
    simpa only [lookup] using tmp.1 row.1
  · exact ⟨trivial,valid⟩

section FFRawAssertions
variable {K V : Type}

theorem marked_tower_FF_raw_fuel_ENTIRE_dictionary (fuel size mu chi : Nat) (present : Bool)
    (enough : size<fuel) (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) :
    MarkedTowerLevelRawTableCorrect (size,mu,chi,present) (markedTowerFFRawFuel [] fuel size mu chi present cache).1 ∧
    MarkedTowerFFCacheModels (markedTowerFFRawFuel [] fuel size mu chi present cache).2 := by
  have sim := marked_tower_FF_raw_fuel_ENTIRE_simulation [] fuel size mu chi present cache
  have run := marked_tower_level_raw_cached_fuel_ENTIRE_dictionary MarkedTowerAssemblyCacheModels
    (markedTowerAssemblyCachedSource [])
    (marked_tower_assembly_cached_source_ENTIRE_callback [] (marked_tower_source_memo_ENTIRE_empty _))
    fuel size mu chi present enough (markedTowerFFContextView cache) models
  refine ⟨by rw [sim.1]; exact run.1,?_⟩
  change MarkedTowerLevelSourceCacheModels (markedTowerFFContextView (markedTowerFFRawFuel [] fuel size mu chi present cache).2)
  rw [sim.2.1]
  exact run.2

theorem marked_tower_FF_mapped_fuel_ENTIRE_dictionary (fuel bound : Nat) (enough : bound≤fuel)
    (signature : LevelSlotSignature) (small : signature.size-1<bound)
    (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) :
    MarkedTowerLevelMappedTableCorrect signature
      (markedTowerFFMappedCached (markedTowerFFRawFuel [] fuel) signature cache).1 ∧
    MarkedTowerFFCacheModels (markedTowerFFMappedCached (markedTowerFFRawFuel [] fuel) signature cache).2 := by
  have sim := marked_tower_FF_mapped_ENTIRE_simulation (markedTowerFFRawFuel [] fuel)
    (markedTowerLevelRawCachedFuel (markedTowerAssemblyCachedSource []) fuel)
    (marked_tower_FF_raw_fuel_ENTIRE_simulation [] fuel) signature cache
  have run := marked_tower_level_raw_mapped_cached_ENTIRE_dictionary MarkedTowerAssemblyCacheModels bound
    (markedTowerLevelRawCachedFuel (markedTowerAssemblyCachedSource []) fuel)
    (fun child smaller mu chi present current modeled =>
      marked_tower_level_raw_cached_fuel_ENTIRE_dictionary MarkedTowerAssemblyCacheModels
        (markedTowerAssemblyCachedSource [])
        (marked_tower_assembly_cached_source_ENTIRE_callback [] (marked_tower_source_memo_ENTIRE_empty _))
        fuel child mu chi present (by omega) current modeled) signature small (markedTowerFFContextView cache) models
  refine ⟨by rw [sim.1]; exact run.1,?_⟩
  change MarkedTowerLevelSourceCacheModels
    (markedTowerFFContextView (markedTowerFFMappedCached (markedTowerFFRawFuel [] fuel) signature cache).2)
  rw [sim.2.1]
  exact run.2

theorem marked_tower_FF_assembly_ENTIRE_dictionary
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) :
    (∀ observe,weightedTableObservation (markedTowerFFAssemblyCached [] rows size present cache).1 observe=
      weightedTableObservation (markedTowerLevelLiteralAssemblyTable
        (markedTowerLevelLiteralWordArray rows.length rows) size present) observe) ∧
    MarkedTowerFFCacheModels (markedTowerFFAssemblyCached [] rows size present cache).2 := by
  have sim := marked_tower_FF_assembly_ENTIRE_simulation [] rows size present cache
  have run := marked_tower_level_raw_assembly_query_ENTIRE_dictionary MarkedTowerAssemblyCacheModels
    (markedTowerAssemblyCachedSource [])
    (marked_tower_assembly_cached_source_ENTIRE_callback [] (marked_tower_source_memo_ENTIRE_empty _))
    rows size present (markedTowerFFContextView cache) models
  refine ⟨by rw [sim.1]; exact run.1,?_⟩
  change MarkedTowerLevelSourceCacheModels (markedTowerFFContextView (markedTowerFFAssemblyCached [] rows size present cache).2)
  rw [sim.2.1]
  exact run.2

/-- A raw cache hit executes no divisions. A miss checks EVERY actual numeric
    stratum and recursively checks the actual mapped-slot miss before pruning. -/
noncomputable def MarkedTowerFFRawFuelAssertions :
    Nat → Nat → Nat → Nat → Bool → MarkedTowerFFContext K V → Prop
  | 0,_,_,_,_,_ => True
  | fuel+1,size,mu,chi,present,cache =>
    match markedTowerNamespaceFind markedTowerFFLevelSelect (size,mu,chi,present) cache.dictionary with
    | some _ => True
    | none => MarkedTowerLevelNumericMissAssertions
        (markedTowerFFMappedCached (markedTowerFFRawFuel [] fuel)) (markedTowerFFAssemblyCached [])
        (fun signature current =>
          match markedTowerSourceMemoFind signature current.mapped with
          | some _ => True
          | none => MarkedTowerFFRawFuelAssertions fuel (signature.size-1)
              (levelSlotRecursiveMarkBudget signature) (levelSlotRecursiveChildBudget signature) signature.absorbed current)
        size mu chi present cache

theorem marked_tower_FF_raw_fuel_ENTIRE_recursive_actual_assertions
    (fuel size mu chi : Nat) (present : Bool) (enough : size<fuel)
    (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) :
    MarkedTowerFFRawFuelAssertions fuel size mu chi present cache ∧
      MarkedTowerFFCacheModels (markedTowerFFRawFuel [] fuel size mu chi present cache).2 := by
  have finalModels := (marked_tower_FF_raw_fuel_ENTIRE_dictionary fuel size mu chi present enough cache models).2
  refine ⟨?_,finalModels⟩
  clear finalModels
  induction fuel generalizing size mu chi present cache with
  | zero => omega
  | succ fuel ih =>
    unfold MarkedTowerFFRawFuelAssertions
    split
    · trivial
    · exact (marked_tower_level_numeric_miss_ENTIRE_recursive_actual_assertions MarkedTowerFFCacheModels
        (markedTowerFFMappedCached (markedTowerFFRawFuel [] fuel)) (markedTowerFFAssemblyCached []) _
        size mu chi present (by
          intro signature positive small current modeled
          have slot := marked_tower_FF_mapped_fuel_ENTIRE_dictionary fuel size (by omega) signature small current modeled
          refine ⟨?_,slot.1.1,slot.1.2,slot.2⟩
          split
          · trivial
          · exact ih (signature.size-1) (levelSlotRecursiveMarkBudget signature)
              (levelSlotRecursiveChildBudget signature) signature.absorbed (by omega) current modeled)
        marked_tower_FF_assembly_ENTIRE_dictionary cache models).1

noncomputable def MarkedTowerFFRawAssertions (size mu chi : Nat) (present : Bool)
    (cache : MarkedTowerFFContext K V) : Prop :=
  MarkedTowerFFRawFuelAssertions (size+1) size mu chi present cache

theorem marked_tower_FF_raw_ENTIRE_recursive_actual_assertions (size mu chi : Nat) (present : Bool)
    (cache : MarkedTowerFFContext K V) (models : MarkedTowerFFCacheModels cache) :
    MarkedTowerFFRawAssertions size mu chi present cache ∧
      MarkedTowerFFCacheModels (markedTowerFFRawSource size mu chi present cache).2 :=
  marked_tower_FF_raw_fuel_ENTIRE_recursive_actual_assertions (size+1) size mu chi present (by omega) cache models
end FFRawAssertions
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
section FullRawNestedAssertions
variable {F G K V : Type}

/-- Join the internal raw FF assertions to its actual M wrapper before any
    subsequent M-table or label-factor pruning. -/
theorem marked_tower_full_M_ENTIRE_raw_and_wrapper_assertions (size mu chi : Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    (MarkedTowerFFRawAssertions size mu chi true cache.ff ∧
      MarkedTowerFFLevelQueryAssertions (.reduced size mu chi) cache.ff) ∧
    MarkedTowerFullCacheModels (markedTowerFullMQuery size mu chi cache).2 := by
  have wrapper := marked_tower_full_M_ENTIRE_actual_assertions size mu chi cache models
  have raw := marked_tower_FF_raw_ENTIRE_recursive_actual_assertions size mu chi true cache.ff models.1
  exact ⟨⟨raw.1,wrapper.1⟩,wrapper.2⟩

/-- The R raw query is checked even if its expanded table is empty. -/
theorem marked_tower_full_R_ENTIRE_raw_and_wrapper_assertions (size mu chi : Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    (MarkedTowerFFRawAssertions size mu chi false cache.ff ∧
      MarkedTowerFFLevelQueryAssertions (.root size mu chi) cache.ff) ∧
    MarkedTowerFullCacheModels {cache with ff:=(markedTowerFFRCached size mu chi cache.ff).2} := by
  have wrapper := marked_tower_full_R_ENTIRE_actual_assertions size mu chi cache models
  have raw := marked_tower_FF_raw_ENTIRE_recursive_actual_assertions size mu chi false cache.ff models.1
  exact ⟨⟨raw.1,wrapper.1⟩,wrapper.2⟩

/-- Checks inside the literal temporary group, retaining the warm M update
    even when the following label factor or complete M table is empty. -/
noncomputable def MarkedTowerFullWTmpRawAssertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  if MarkedTowerNativeWGroupRejected size marks em sigma sing j then True else
  (MarkedTowerFFRawAssertions (sing+sigma+j+1) sigma j true cache.ff ∧
    MarkedTowerFFLevelQueryAssertions (.reduced (sing+sigma+j+1) sigma j) cache.ff) ∧
    let called := markedTowerFullMQuery (sing+sigma+j+1) sigma j cache
    if markedTowerNumericWParentLabelFactor size marks em sigma sing=0 then True else
      MarkedTowerFullVisitAssertions (markedTowerFullWMItem query size marks em sigma sing depth)
        (fun entry => MarkedTowerFullWChildrenAssertions query assertQuery depth entry.1.2
          (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em)))
          (fun _ => 0) 1) called.1 called.2

theorem marked_tower_full_W_tmp_ENTIRE_nested_raw_assertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (size marks : Nat) (em : Bool) (positive : 0<size)
    (callback : ∀ child,child<size → ∀ marks em d,0<d → ∀ cache,
      MarkedTowerFullCacheModels cache → assertQuery child marks em d cache ∧
        MarkedTowerFullCacheModels (query child marks em d cache).2)
    (sigma sing j depth : Nat) (cache : MarkedTowerFullContext F G K V)
    (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullWTmpRawAssertions query assertQuery size marks em sigma sing j depth cache ∧
      MarkedTowerFullCacheModels (markedTowerFullWTmp query size marks em sigma sing j depth cache).2 := by
  unfold MarkedTowerFullWTmpRawAssertions markedTowerFullWTmp
  split
  · exact ⟨trivial,models⟩
  · have queried := marked_tower_full_M_ENTIRE_raw_and_wrapper_assertions (sing+sigma+j+1) sigma j cache models
    dsimp only [markedTowerFullBind]
    split
    · exact ⟨⟨queried.1,trivial⟩,queried.2⟩
    · have visited := marked_tower_full_visit_ENTIRE_actual_assertions
        (markedTowerFullWMItem query size marks em sigma sing depth)
        (fun entry => MarkedTowerFullWChildrenAssertions query assertQuery depth entry.1.2
          (size-1-sigma-sing) (marks-bitValue em-sigma) (size-marks-(sing+bitValue (!em))) (fun _ => 0) 1)
        (markedTowerFullMQuery (sing+sigma+j+1) sigma j cache).1
        (by
          intro entry _ current currentModels
          exact marked_tower_full_children_ENTIRE_nested_assertions query assertQuery size depth callback
            entry.1.2 _ _ _ (by omega) _ _ current currentModels)
        _ queried.2
      exact ⟨⟨queried.1,visited.1⟩,visited.2⟩

noncomputable def MarkedTowerFullWGroupRawAssertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (size marks : Nat) (em : Bool) (sigma sing j depth : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  MarkedTowerFullWTmpRawAssertions query assertQuery size marks em sigma sing j depth cache ∧
    ∀ row∈(markedTowerFullWTmp query size marks em sigma sing j depth cache).1,
      row.2%(Factorial j : Int)=0

noncomputable def MarkedTowerFullWOutRawAssertions
    (query : MarkedTowerFullWQuery F G K V) (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  if bitValue em≤marks ∧ marks+bitValue (!em)≤size then
    MarkedTowerFullVisitAssertions
      (fun sigma => markedTowerFullFlatMap (fun j =>
        markedTowerFullFlatMap (fun sing => markedTowerFullWDividedGroup query size marks em sigma sing j depth)
          (List.range size)) (List.range (marks-bitValue em+1)))
      (fun sigma => MarkedTowerFullVisitAssertions
        (fun j => markedTowerFullFlatMap (fun sing => markedTowerFullWDividedGroup query size marks em sigma sing j depth)
          (List.range size))
        (fun j => MarkedTowerFullVisitAssertions
          (fun sing => markedTowerFullWDividedGroup query size marks em sigma sing j depth)
          (fun sing => MarkedTowerFullWGroupRawAssertions query assertQuery size marks em sigma sing j depth)
          (List.range size)) (List.range (marks-bitValue em+1)))
      (List.range (marks-bitValue em+1)) cache
  else True

theorem marked_tower_full_W_out_ENTIRE_nested_raw_assertions
    (assertQuery : MarkedTowerFullWAssertionQuery F G K V)
    (fuel size marks : Nat) (em : Bool) (enough : size≤fuel) (depth : Nat)
    (callback : ∀ child,child<size → ∀ marks em d,0<d → ∀ cache,
      MarkedTowerFullCacheModels cache → assertQuery child marks em d cache ∧
        MarkedTowerFullCacheModels (markedTowerFullWFuel fuel child marks em d cache).2)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullWOutRawAssertions (markedTowerFullWFuel fuel) assertQuery size marks em (depth+1) cache ∧
      MarkedTowerFullCacheModels (markedTowerFullWOut (markedTowerFullWFuel fuel) size marks em (depth+1) cache).2 := by
  unfold MarkedTowerFullWOutRawAssertions markedTowerFullWOut
  split
  · rename_i validState
    have positive : 0<size := by
      cases em <;> simp only [Bool.not_true,Bool.not_false,bitValue] at validState <;> omega
    dsimp only [markedTowerFullBind]
    apply marked_tower_full_visit_ENTIRE_actual_assertions
    · intro sigma sigmaMember current currentModels
      apply marked_tower_full_visit_ENTIRE_actual_assertions
      · intro j jMember next nextModels
        apply marked_tower_full_visit_ENTIRE_actual_assertions
        · intro sing _ before beforeModels
          have inside := marked_tower_full_W_tmp_ENTIRE_nested_raw_assertions
            (markedTowerFullWFuel fuel) assertQuery size marks em positive callback sigma sing j (depth+1) before beforeModels
          exact ⟨⟨inside.1,marked_tower_full_W_tmp_ENTIRE_every_actual_row_assertion size marks em validState fuel enough
            sigma sing j depth (List.mem_range.mp sigmaMember) (List.mem_range.mp jMember) before beforeModels⟩,inside.2⟩
        · exact nextModels
      · exact currentModels
    · exact models
  · exact ⟨trivial,models⟩

/-- Only checks executed on a cache MISS occur in the trace. Every descendant
    uses the precise remaining fuel and actual returned FF/TT cache. -/
noncomputable def MarkedTowerFullWFuelRawAssertions : Nat → MarkedTowerFullWAssertionQuery F G K V
  | 0,_,_,_,_,_ => True
  | fuel+1,size,marks,em,depth,cache =>
    match markedTowerContextFindW (size,marks,em,depth) cache.tt with
    | some _ => True
    | none => MarkedTowerFullWOutRawAssertions (markedTowerFullWFuel fuel)
        (MarkedTowerFullWFuelRawAssertions fuel) size marks em depth cache

theorem marked_tower_full_W_fuel_ENTIRE_recursive_actual_raw_assertions
    (fuel size marks : Nat) (em : Bool) (depth : Nat) (positiveDepth : 0<depth) (enough : size<fuel)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullWFuelRawAssertions fuel size marks em depth cache ∧
      MarkedTowerFullCacheModels (markedTowerFullWFuel fuel size marks em depth cache).2 := by
  refine ⟨?_,marked_tower_full_W_fuel_ENTIRE_models fuel size marks em depth enough cache models⟩
  induction fuel generalizing size marks em depth cache with
  | zero => omega
  | succ fuel ih =>
    cases found : markedTowerContextFindW (size,marks,em,depth) cache.tt with
    | some table => simp only [MarkedTowerFullWFuelRawAssertions,found]
    | none =>
      simp only [MarkedTowerFullWFuelRawAssertions,found]
      cases depth with
      | zero => omega
      | succ depth =>
        exact (marked_tower_full_W_out_ENTIRE_nested_raw_assertions
          (MarkedTowerFullWFuelRawAssertions fuel) fuel size marks em (by omega) depth
          (fun child smaller childMarks childEntry childDepth positive current currentModels =>
            ⟨ih child childMarks childEntry childDepth positive (by omega) current currentModels,
              marked_tower_full_W_fuel_ENTIRE_models fuel child childMarks childEntry childDepth (by omega) current currentModels⟩)
          cache models).1

noncomputable def MarkedTowerFullWRawAssertions (size marks : Nat) (em : Bool) (depth : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  MarkedTowerFullWFuelRawAssertions (size+1) size marks em depth cache

theorem marked_tower_full_W_ENTIRE_recursive_actual_raw_assertions
    (size marks : Nat) (em : Bool) (depth : Nat) (positiveDepth : 0<depth)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullWRawAssertions size marks em depth cache ∧
      MarkedTowerFullCacheModels (markedTowerFullW size marks em depth cache).2 :=
  marked_tower_full_W_fuel_ENTIRE_recursive_actual_raw_assertions (size+1) size marks em depth positiveDepth (by omega) cache models

/-- All actual recursive W calls and their nested M/W assertions in the
    original R-table visit order; no cache is reset between R entries. -/
noncomputable def MarkedTowerFullRootTraversalRawAssertions (parent remaining proper free : Nat) :
    FiniteWeightedTable (List Nat) → MarkedTowerFullContext F G K V → Prop
  | [],_ => True
  | entry::entries,cache =>
    MarkedTowerFullWChildrenAssertions markedTowerFullW MarkedTowerFullWRawAssertions 0
      (entry.1.map (fun t => (t,false))) remaining proper free (fun _ => 0) 1 cache ∧
    MarkedTowerFullRootTraversalRawAssertions parent remaining proper free entries
      (markedTowerFullWChildrenDictionary markedTowerFullW 0
        (entry.1.map (fun t => (t,false))) remaining proper free cache).2

theorem marked_tower_full_root_traversal_ENTIRE_nested_raw_assertions (parent remaining proper free : Nat)
    (entries : FiniteWeightedTable (List Nat))
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullRootTraversalRawAssertions parent remaining proper free entries cache ∧
      MarkedTowerFullCacheModels (markedTowerFullRecursiveRootRTraversal parent remaining proper free entries cache).2 := by
  induction entries generalizing cache with
  | nil => exact ⟨trivial,models⟩
  | cons entry entries ih =>
    have children := marked_tower_full_children_ENTIRE_nested_assertions
      markedTowerFullW MarkedTowerFullWRawAssertions (remaining+1) 0
      (fun child _ childMarks childEntry childDepth positive current currentModels =>
        marked_tower_full_W_ENTIRE_recursive_actual_raw_assertions child childMarks childEntry childDepth positive current currentModels)
      (entry.1.map (fun t => (t,false))) remaining proper free (by omega) (fun _ => 0) 1 cache models
    have rest := ih (markedTowerFullWChildrenDictionary markedTowerFullW 0
      (entry.1.map (fun t => (t,false))) remaining proper free cache).2 children.2
    exact ⟨⟨children.1,rest.1⟩,rest.2⟩

/-- The rejected groups execute no queries. Every accepted group's R query is
    checked before the empty-table/zero-factor branches, followed by actual W. -/
noncomputable def MarkedTowerFullRootGroupNestedRawAssertions (plain proper sigma sing j : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  if proper-sigma<j ∨ plain+proper-sigma-sing<2*j then True else
    (MarkedTowerFFRawAssertions (sing+sigma+j) sigma j false cache.ff ∧
      MarkedTowerFFLevelQueryAssertions (.root (sing+sigma+j) sigma j) cache.ff) ∧
    let root := markedTowerFFRCached (sing+sigma+j) sigma j cache.ff
    if root.1=[] then True else
    if Binomial plain sing*Binomial proper sigma=0 then True else
      MarkedTowerFullRootTraversalRawAssertions (plain+proper+1) (plain+proper-sigma-sing)
        (proper-sigma) (plain-sing) root.1 {cache with ff:=root.2}

theorem marked_tower_full_root_group_ENTIRE_nested_raw_assertions (plain proper sigma sing j : Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullRootGroupNestedRawAssertions plain proper sigma sing j cache ∧
      MarkedTowerFullCacheModels (markedTowerFullLiteralRootGroup plain proper sigma sing j cache).2 := by
  unfold MarkedTowerFullRootGroupNestedRawAssertions markedTowerFullLiteralRootGroup
  split
  · exact ⟨trivial,models⟩
  · have root := marked_tower_full_R_ENTIRE_raw_and_wrapper_assertions (sing+sigma+j) sigma j cache models
    dsimp only
    split
    · exact ⟨⟨root.1,trivial⟩,root.2⟩
    · split
      · exact ⟨⟨root.1,trivial⟩,root.2⟩
      · have children := marked_tower_full_root_traversal_ENTIRE_nested_raw_assertions
          (plain+proper+1) (plain+proper-sigma-sing) (proper-sigma) (plain-sing)
          (markedTowerFFRCached (sing+sigma+j) sigma j cache.ff).1
          {cache with ff:=(markedTowerFFRCached (sing+sigma+j) sigma j cache.ff).2} root.2
        exact ⟨⟨root.1,children.1⟩,children.2⟩

noncomputable def MarkedTowerFullRootGroupsNestedRawAssertions (plain proper : Nat) :
    List (Nat×Nat×Nat) → MarkedTowerFullContext F G K V → Prop
  | [],_ => True
  | group::groups,cache =>
    MarkedTowerFullRootGroupNestedRawAssertions plain proper group.1 group.2.2 group.2.1 cache ∧
    MarkedTowerFullRootGroupsNestedRawAssertions plain proper groups
      (markedTowerFullLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache).2

theorem marked_tower_full_root_groups_ENTIRE_nested_raw_assertions (plain proper : Nat)
    (groups : List (Nat×Nat×Nat))
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullRootGroupsNestedRawAssertions plain proper groups cache ∧
      MarkedTowerFullCacheModels (markedTowerFullLiteralRootGroupRun plain proper groups cache).2 := by
  induction groups generalizing cache with
  | nil => exact ⟨trivial,models⟩
  | cons group groups ih =>
    have head := marked_tower_full_root_group_ENTIRE_nested_raw_assertions plain proper group.1 group.2.2 group.2.1 cache models
    have rest := ih (markedTowerFullLiteralRootGroup plain proper group.1 group.2.2 group.2.1 cache).2 head.2
    exact ⟨⟨head.1,rest.1⟩,rest.2⟩

/-- All recursive W, R/M wrapper, FF stratum and mapped-slot assertions at
    their actual successive states, including the initial raw flat census. -/
noncomputable def MarkedTowerFullRootNestedRawAssertions (plain proper : Nat)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  MarkedTowerFFRawAssertions (plain+proper) proper 0 false cache.ff ∧
    MarkedTowerFullRootGroupsNestedRawAssertions plain proper (markedTowerSourceLiteralRootGroups plain proper)
      (markedTowerFullRawFlatRootCensus plain proper cache).2

theorem marked_tower_full_root_ENTIRE_nested_raw_assertions (plain proper : Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullRootNestedRawAssertions plain proper cache := by
  have full := marked_tower_full_raw_flat_ENTIRE_simulation plain proper cache
  have context := marked_tower_context_raw_flat_ENTIRE_simulation plain proper (markedTowerFullContextView cache)
  have flat := marked_tower_source_raw_flat_root_ENTIRE_execution plain proper (markedTowerFullRecursiveView cache) models
  have after : MarkedTowerFullCacheModels (markedTowerFullRawFlatRootCensus plain proper cache).2 := by
    change MarkedTowerSourceRecursiveCacheModels (markedTowerSourceContextView _)
    rw [full.2.1,context.2.1]
    exact flat.2.1
  exact ⟨(marked_tower_FF_raw_ENTIRE_recursive_actual_assertions (plain+proper) proper 0 false cache.ff models.1).1,
    (marked_tower_full_root_groups_ENTIRE_nested_raw_assertions plain proper _ _ after).1⟩

/-- The ENTIRE original physical census, both complete dictionaries, every
    foreign entry, actual root divisions AND every nested W/wrapper assertion. -/
theorem marked_tower_full_root_ENTIRE_original_recursive_execution_raw_assertions
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerFullLiteralRootCensus plain proper cache
    run.1=(markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length ∧
      MarkedTowerFullCacheModels run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView run.2.tt=markedTowerContextForeignView cache.tt ∧
      MarkedTowerFullRootParentAssertions plain proper (markedTowerSourceLiteralRootGroups plain proper)
        (markedTowerFullRawFlatRootCensus plain proper cache).2 ∧
      MarkedTowerFullRootNestedRawAssertions plain proper cache := by
  have original := marked_tower_full_root_ENTIRE_original_execution_assertions vertices header marks cache models
  exact ⟨original.1,original.2.1,original.2.2.1,original.2.2.2.1,original.2.2.2.2.1,
    original.2.2.2.2.2,marked_tower_full_root_ENTIRE_nested_raw_assertions _ _ cache models⟩

/-- Every requested selfcore order checks descendants at the state left by
    the previous complete order, retaining the genuine full request schedule. -/
noncomputable def MarkedTowerFullSelfcoreRequestsRawAssertions :
    List Nat → MarkedTowerFullContext F G K V → Prop
  | [],_ => True
  | n::orders,cache => MarkedTowerFullRootNestedRawAssertions (n-2) 1 cache ∧
      MarkedTowerFullSelfcoreRequestsRawAssertions orders (markedTowerFullLiteralRootCensus (n-2) 1 cache).2

theorem marked_tower_full_selfcore_ENTIRE_requests_nested_raw_assertions (orders : List Nat)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullSelfcoreRequestsRawAssertions orders cache := by
  induction orders generalizing cache with
  | nil => trivial
  | cons n orders ih =>
    have head := marked_tower_full_root_ENTIRE_execution (n-2) 1 cache models
    exact ⟨marked_tower_full_root_ENTIRE_nested_raw_assertions (n-2) 1 cache models,ih _ head.2.1⟩

noncomputable def MarkedTowerFullSelfcoreIntegerRawAssertions (nmax : Int)
    (cache : MarkedTowerFullContext F G K V) : Prop :=
  if nmax<2 then True else
    MarkedTowerFullSelfcoreRequestsRawAssertions (List.range' 2 (nmax.toNat-1)) cache

theorem marked_tower_full_selfcore_ENTIRE_inclusive_nested_raw_assertions (nmax : Int)
    (cache : MarkedTowerFullContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullSelfcoreIntegerRawAssertions nmax cache := by
  unfold MarkedTowerFullSelfcoreIntegerRawAssertions
  split
  · trivial
  · exact marked_tower_full_selfcore_ENTIRE_requests_nested_raw_assertions _ cache models

/-- The entire complete-selector selfcore slice, both runtime dictionaries,
    all foreign entries and EVERY actually visited nested W/wrapper assertion. -/
theorem marked_tower_full_selfcore_ENTIRE_complete_selector_recursive_raw_assertions
    {Other : Type} (nmax : Int) (cache : MarkedTowerFullContext F G K V)
    (models : MarkedTowerFullCacheModels cache)
    (state : ValidHeaderCompleteSelectorState Other) (valid : ValidHeaderCompleteSelectorModels state) :
    let root := markedTowerFullSelfcoreIntegerSequence nmax cache
    ∃ values updated,validHeaderCompleteSelector "labeled_reducible_selfcores" nmax state=
      some (.ok (values,updated)) ∧
      values=root.1.map (fun n : Nat => (n : Int)) ∧
      ValidHeaderCompleteSelectorModels updated ∧
      updated.elections=state.elections ∧ updated.strong=state.strong ∧
      MarkedTowerFullCacheModels root.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView root.2.tt ∧
      markedTowerFFForeignView root.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerContextForeignView root.2.tt=markedTowerContextForeignView cache.tt ∧
      MarkedTowerFullSelfcoreIntegerRawAssertions nmax cache := by
  obtain ⟨values,updated,run,agree,updatedModels,elections,strong,rootModels,subset,ff,tt⟩ :=
    marked_tower_full_selfcore_ENTIRE_complete_selector_execution nmax cache models state valid
  exact ⟨values,updated,run,agree,updatedModels,elections,strong,rootModels,subset,ff,tt,
    marked_tower_full_selfcore_ENTIRE_inclusive_nested_raw_assertions nmax cache models⟩

/-- Cold actual FF/TT/LRU execution has the complete native sequence and all
    visited W/root/wrapper/raw-DFS assertions, with no warm-state premise. -/
theorem marked_tower_full_selfcore_ENTIRE_cold_native_raw_assertions (nmax : Int) :
    let cache := markedTowerFullColdCache (F:=F) (G:=G) (K:=K) (V:=V)
    let run := markedTowerFullSelfcoreIntegerSequence nmax cache
    OeisLabeledSelfcoreNativeTable nmax=run.1.map (fun n : Nat => (n : Int)) ∧
      validHeaderCompleteSelectorNativeTable .selfcore nmax=run.1.map (fun n : Nat => (n : Int)) ∧
      MarkedTowerFullCacheModels run.2 ∧
      markedTowerFFForeignView run.2.ff=[] ∧ markedTowerContextForeignView run.2.tt=[] ∧
      MarkedTowerFullSelfcoreIntegerRawAssertions nmax cache := by
  have native := marked_tower_full_selfcore_ENTIRE_cold_native_execution (F:=F) (G:=G) (K:=K) (V:=V) nmax
  exact ⟨native.1,native.2.1,native.2.2.1,native.2.2.2.1,native.2.2.2.2,
    marked_tower_full_selfcore_ENTIRE_inclusive_nested_raw_assertions nmax _ marked_tower_full_ENTIRE_cold_models⟩

end FullRawNestedAssertions
end ReducibleFlow.Formal

-- FR532: actual scalar degree-disk caller, original graph census and complete native selfcore histories.

namespace ReducibleFlow.Formal
open Classical

/-- Parsed degree-disk keys, degree tuples and weights retain signed integers. -/
abbrev MarkedTowerDegreeDisk := List ((Int×Int)×FiniteWeightedTable (List Int))

/-- The degdisk key occupies the same TT dictionary as W and arbitrary other keys. -/
abbrev MarkedTowerDiskContext (F G K V : Type) :=
  MarkedTowerFullContext F G (Option K) (Sum MarkedTowerDegreeDisk V)

def markedTowerContextForeignNamespaceSelect {K V A : Type} (select : K×V → Option A) :
    Sum (K×V) MarkedTowerWCacheEntry → Option A
  | .inl pair => select pair
  | .inr _ => none

def markedTowerDegreeDiskForeignSelect {K V : Type} :
    (Option K×Sum MarkedTowerDegreeDisk V) → Option (Unit×MarkedTowerDegreeDisk)
  | (none,.inl disk) => some ((),disk)
  | _ => none

def markedTowerDegreeDiskSelect {K V : Type} :
    Sum (Option K×Sum MarkedTowerDegreeDisk V) MarkedTowerWCacheEntry →
      Option (Unit×MarkedTowerDegreeDisk)
  := markedTowerContextForeignNamespaceSelect markedTowerDegreeDiskForeignSelect

def markedTowerDegreeDiskBuild {K V : Type} (value : Unit×MarkedTowerDegreeDisk) :
    Sum (Option K×Sum MarkedTowerDegreeDisk V) MarkedTowerWCacheEntry :=
  .inl (none,.inl value.2)

def markedTowerDegreeDiskExternalSelect {K V : Type} :
    (Option K×Sum MarkedTowerDegreeDisk V) → Option (Option K×Sum MarkedTowerDegreeDisk V)
  | (none,.inl _) => none
  | pair => some pair

/-- Every other TT entry, including arbitrary unrecognized payloads, in its order. -/
def markedTowerDegreeDiskExternalView {K V : Type}
    (tt : MarkedTowerContextDictionary (Option K) (Sum MarkedTowerDegreeDisk V)) :=
  markedTowerNamespaceView markedTowerDegreeDiskExternalSelect (markedTowerContextForeignView tt)

section DegreeDisk
variable {F G K V : Type}

theorem marked_tower_context_ENTIRE_foreign_namespace {A : Type}
    (select : K×V → Option A) (tt : MarkedTowerContextDictionary K V) :
    markedTowerNamespaceView (markedTowerContextForeignNamespaceSelect select) tt=
      markedTowerNamespaceView select (markedTowerContextForeignView tt) := by
  induction tt with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | inl pair =>
      simp only [markedTowerNamespaceView,markedTowerContextForeignView,markedTowerContextForeignNamespaceSelect]
      cases select pair <;> simp_all
    | inr pair => exact ih

theorem marked_tower_degree_disk_ENTIRE_foreign_preservation
    (left right : MarkedTowerContextDictionary (Option K) (Sum MarkedTowerDegreeDisk V))
    (same : markedTowerContextForeignView left=markedTowerContextForeignView right) :
    markedTowerNamespaceFind markedTowerDegreeDiskSelect () left=
      markedTowerNamespaceFind markedTowerDegreeDiskSelect () right ∧
      markedTowerDegreeDiskExternalView left=markedTowerDegreeDiskExternalView right := by
  constructor
  · rw [marked_tower_namespace_ENTIRE_lookup,marked_tower_namespace_ENTIRE_lookup]
    have view (tt : MarkedTowerContextDictionary (Option K) (Sum MarkedTowerDegreeDisk V)) :
        markedTowerNamespaceView markedTowerDegreeDiskSelect tt=
          markedTowerNamespaceView markedTowerDegreeDiskForeignSelect (markedTowerContextForeignView tt) :=
      marked_tower_context_ENTIRE_foreign_namespace markedTowerDegreeDiskForeignSelect tt
    rw [view,view,same]
  · unfold markedTowerDegreeDiskExternalView
    rw [same]

theorem marked_tower_degree_disk_ENTIRE_assignment
    (disk : MarkedTowerDegreeDisk)
    (tt : MarkedTowerContextDictionary (Option K) (Sum MarkedTowerDegreeDisk V)) :
    let updated := markedTowerNamespaceStore markedTowerDegreeDiskSelect markedTowerDegreeDiskBuild () disk tt
    markedTowerNamespaceFind markedTowerDegreeDiskSelect () updated=some disk ∧
      markedTowerContextWView updated=markedTowerContextWView tt ∧
      markedTowerDegreeDiskExternalView updated=markedTowerDegreeDiskExternalView tt := by
  constructor
  · rw [marked_tower_namespace_ENTIRE_lookup,
      marked_tower_namespace_ENTIRE_assignment markedTowerDegreeDiskSelect markedTowerDegreeDiskBuild
        (fun _ => rfl) () disk tt]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _
  · have disjoint (entry : Sum (Option K×Sum MarkedTowerDegreeDisk V) MarkedTowerWCacheEntry)
        (selected : markedTowerDegreeDiskSelect entry≠none) :
        (match entry with | .inl _ => none | .inr value => some value)=none := by
      cases entry with
      | inl pair => rfl
      | inr value => exact False.elim (selected rfl)
    have wview (rows : MarkedTowerContextDictionary (Option K) (Sum MarkedTowerDegreeDisk V)) :
        markedTowerNamespaceView (fun entry => match entry with | .inl _ => none | .inr value => some value) rows=
          markedTowerContextWView rows := by
      induction rows with
      | nil => rfl
      | cons entry rest ih => cases entry <;> simp_all [markedTowerNamespaceView,markedTowerContextWView]
    constructor
    · rw [←wview,←wview]
      exact marked_tower_namespace_ENTIRE_other_assignment _ _ _ disjoint (fun _ => rfl) _ _ _
    · have outside (entry : Sum (Option K×Sum MarkedTowerDegreeDisk V) MarkedTowerWCacheEntry)
          (selected : markedTowerDegreeDiskSelect entry≠none) :
          (markedTowerContextForeignNamespaceSelect markedTowerDegreeDiskExternalSelect entry)=none := by
        cases entry with
        | inr value => rfl
        | inl pair =>
          rcases pair with ⟨key,value⟩
          cases key <;> cases value <;>
            simp_all [markedTowerDegreeDiskSelect,markedTowerDegreeDiskForeignSelect,markedTowerDegreeDiskExternalSelect,markedTowerContextForeignNamespaceSelect]
      unfold markedTowerDegreeDiskExternalView
      rw [←marked_tower_context_ENTIRE_foreign_namespace,←marked_tower_context_ENTIRE_foreign_namespace]
      exact marked_tower_namespace_ENTIRE_other_assignment
        (markedTowerDegreeDiskSelect (K:=K) (V:=V)) (markedTowerDegreeDiskBuild (K:=K) (V:=V))
        (markedTowerContextForeignNamespaceSelect markedTowerDegreeDiskExternalSelect)
        outside (fun _ => rfl) () disk tt

/-- Literal _deg_disk on the frozen absent-file branch; an existing disk is reused. -/
noncomputable def markedTowerDegreeDiskLoad (cache : MarkedTowerDiskContext F G K V) :
    MarkedTowerDegreeDisk×MarkedTowerDiskContext F G K V :=
  match markedTowerNamespaceFind markedTowerDegreeDiskSelect () cache.tt with
  | some disk => (disk,cache)
  | none => ([],{cache with tt :=
      markedTowerNamespaceStore markedTowerDegreeDiskSelect markedTowerDegreeDiskBuild () [] cache.tt})

/-- Reachable absent-file states may have an uninitialized or an empty disk. -/
def MarkedTowerDegreeDiskEmpty (cache : MarkedTowerDiskContext F G K V) : Prop :=
  ∀ disk,markedTowerNamespaceFind markedTowerDegreeDiskSelect () cache.tt=some disk → disk=[]

theorem marked_tower_degree_disk_ENTIRE_load (cache : MarkedTowerDiskContext F G K V) :
    let run := markedTowerDegreeDiskLoad cache
    markedTowerNamespaceFind markedTowerDegreeDiskSelect () run.2.tt=some run.1 ∧
      run.2.ff=cache.ff ∧ markedTowerContextWView run.2.tt=markedTowerContextWView cache.tt ∧
      markedTowerDegreeDiskExternalView run.2.tt=markedTowerDegreeDiskExternalView cache.tt := by
  unfold markedTowerDegreeDiskLoad
  cases found : markedTowerNamespaceFind markedTowerDegreeDiskSelect () cache.tt with
  | some disk => exact ⟨found,rfl,rfl,rfl⟩
  | none =>
    have assigned := marked_tower_degree_disk_ENTIRE_assignment (K:=K) (V:=V) [] cache.tt
    exact ⟨assigned.1,rfl,assigned.2⟩

theorem marked_tower_degree_disk_ENTIRE_empty_load
    (cache : MarkedTowerDiskContext F G K V) (empty : MarkedTowerDegreeDiskEmpty cache) :
    (markedTowerDegreeDiskLoad cache).1=[] ∧ MarkedTowerDegreeDiskEmpty (markedTowerDegreeDiskLoad cache).2 := by
  have value : (markedTowerDegreeDiskLoad cache).1=[] := by
    unfold markedTowerDegreeDiskLoad
    cases found : markedTowerNamespaceFind markedTowerDegreeDiskSelect () cache.tt with
    | none => rfl
    | some disk => exact empty disk found
  refine ⟨value,?_⟩
  intro disk found
  have lookup := (marked_tower_degree_disk_ENTIRE_load cache).1
  rw [value,found] at lookup
  exact Option.some.inj lookup

theorem marked_tower_degree_disk_ENTIRE_load_models
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache) :
    MarkedTowerFullCacheModels (markedTowerDegreeDiskLoad cache).2 := by
  have loaded := marked_tower_degree_disk_ENTIRE_load cache
  change MarkedTowerFFCacheModels (markedTowerDegreeDiskLoad cache).2.ff ∧
    MarkedTowerSourceWCacheModels (markedTowerContextWView (markedTowerDegreeDiskLoad cache).2.tt)
  rw [loaded.2.1,loaded.2.2.1]
  exact models

/-- Actual scalar caller: signed guard, disk sum shortcut, otherwise full raw-flat-first recursion. -/
noncomputable def markedTowerDiskSCoreQuery (n s : Int) (cache : MarkedTowerDiskContext F G K V) :
    Except (Int×Int) Int×MarkedTowerDiskContext F G K V :=
  if s-1<1 ∨ n<s then (.error (n,s),cache) else
  let loaded := markedTowerDegreeDiskLoad cache
  match markedTowerSourceMemoFind (n,s) loaded.1 with
  | some table => (.ok (weightedTableObservation table (fun _ => 1)),loaded.2)
  | none =>
    let run := markedTowerFullLiteralRootCensus (n-s).toNat (s-1).toNat loaded.2
    (.ok (run.1 : Int),run.2)

theorem marked_tower_degree_disk_scalar_ENTIRE_invalid (n s : Int)
    (invalid : s-1<1 ∨ n<s) (cache : MarkedTowerDiskContext F G K V) :
    markedTowerDiskSCoreQuery n s cache=(.error (n,s),cache) := by
  simp only [markedTowerDiskSCoreQuery,ite_eq_left invalid]

/-- A disk hit returns its literal signed sum; this does not assume external data correctness. -/
theorem marked_tower_degree_disk_scalar_ENTIRE_hit (n s : Int)
    (valid : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerDiskContext F G K V)
    (table : FiniteWeightedTable (List Int))
    (found : markedTowerSourceMemoFind (n,s) (markedTowerDegreeDiskLoad cache).1=some table) :
    markedTowerDiskSCoreQuery n s cache=
      (.ok (weightedTableObservation table (fun _ => 1)),(markedTowerDegreeDiskLoad cache).2) := by
  simp only [markedTowerDiskSCoreQuery,ite_eq_right valid,found]

/-- The complete caller from every reachable absent-file state executes its genuine fallback. -/
theorem marked_tower_degree_disk_scalar_ENTIRE_empty_route (n s : Int)
    (valid : ¬(s-1<1 ∨ n<s)) (cache : MarkedTowerDiskContext F G K V)
    (empty : MarkedTowerDegreeDiskEmpty cache) :
    markedTowerDiskSCoreQuery n s cache=
      let run := markedTowerFullLiteralRootCensus (n-s).toNat (s-1).toNat (markedTowerDegreeDiskLoad cache).2
      (.ok (run.1 : Int),run.2) := by
  rw [markedTowerDiskSCoreQuery,ite_eq_right valid]
  dsimp only
  rw [(marked_tower_degree_disk_ENTIRE_empty_load cache empty).1]
  rfl


/-- Full checks are evaluated at the post-loader entry state, as in the caller. -/
noncomputable def MarkedTowerDiskSCoreAssertions (n s : Int)
    (cache : MarkedTowerDiskContext F G K V) : Prop :=
  if s-1<1 ∨ n<s then True else
  let loaded := markedTowerDegreeDiskLoad cache
  match markedTowerSourceMemoFind (n,s) loaded.1 with
  | some _ => True
  | none =>
    MarkedTowerFullRootParentAssertions (n-s).toNat (s-1).toNat
      (markedTowerSourceLiteralRootGroups (n-s).toNat (s-1).toNat)
      (markedTowerFullRawFlatRootCensus (n-s).toNat (s-1).toNat loaded.2).2 ∧
    MarkedTowerFullRootNestedRawAssertions (n-s).toNat (s-1).toNat loaded.2

theorem marked_tower_degree_disk_ENTIRE_empty_transport
    (left right : MarkedTowerDiskContext F G K V)
    (same : markedTowerContextForeignView left.tt=markedTowerContextForeignView right.tt)
    (empty : MarkedTowerDegreeDiskEmpty right) : MarkedTowerDegreeDiskEmpty left := by
  intro disk found
  apply empty disk
  rw [←(marked_tower_degree_disk_ENTIRE_foreign_preservation left.tt right.tt same).1]
  exact found

/-- Scalar count, both dictionaries, all other namespaces and the persistent empty
    loader invariant, for every admissible order and number of proper marks. -/
theorem marked_tower_degree_disk_scalar_ENTIRE_execution (plain proper : Nat) (positive : 0<proper)
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache)
    (empty : MarkedTowerDegreeDiskEmpty cache) :
    let run := markedTowerDiskSCoreQuery (plain+proper+1) (proper+1) cache
    run.1=.ok (markedTowerNativeRootKeyFirstCensus plain proper : Int) ∧
      MarkedTowerFullCacheModels run.2 ∧ MarkedTowerDegreeDiskEmpty run.2 ∧
      markedTowerNamespaceFind markedTowerDegreeDiskSelect () run.2.tt=some [] ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerDegreeDiskExternalView run.2.tt=markedTowerDegreeDiskExternalView cache.tt := by
  have guard : ¬((proper+1 : Int)-1<1 ∨ (plain+proper+1 : Int)<proper+1) := by omega
  have plainEq : ((plain+proper+1 : Int)-(proper+1)).toNat=plain := by omega
  have properEq : ((proper+1 : Int)-1).toNat=proper := by omega
  have route := marked_tower_degree_disk_scalar_ENTIRE_empty_route
    (plain+proper+1) (proper+1) guard cache empty
  rw [plainEq,properEq] at route
  change _ ∧ _
  rw [route]
  have loaded := marked_tower_degree_disk_ENTIRE_load cache
  have loadedEmpty := marked_tower_degree_disk_ENTIRE_empty_load cache empty
  have root := marked_tower_full_root_ENTIRE_execution plain proper (markedTowerDegreeDiskLoad cache).2
    (marked_tower_degree_disk_ENTIRE_load_models cache models)
  have foreign := marked_tower_degree_disk_ENTIRE_foreign_preservation _ _ root.2.2.2.2
  refine ⟨congrArg (fun n : Nat => Except.ok (n : Int)) root.1,root.2.1,
    marked_tower_degree_disk_ENTIRE_empty_transport _ _ root.2.2.2.2 loadedEmpty.2,?_,?_,?_,?_⟩
  · rw [foreign.1,loaded.1,loadedEmpty.1]
  · rw [←loaded.2.2.1]
    exact root.2.2.1
  · exact root.2.2.2.1.trans (congrArg markedTowerFFForeignView loaded.2.1)
  · exact foreign.2.trans loaded.2.2.2

/-- ENTIRE original physical graph population, actual signed scalar guard,
    loader initialization, both runtime dictionaries and every executed assertion. -/
theorem marked_tower_degree_disk_scalar_ENTIRE_original_execution
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (positive : 0<(markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache)
    (empty : MarkedTowerDegreeDiskEmpty cache) :
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    let run := markedTowerDiskSCoreQuery vertices.elements.length (proper+1) cache
    run.1=.ok ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length : Int) ∧
      MarkedTowerFullCacheModels run.2 ∧ MarkedTowerDegreeDiskEmpty run.2 ∧
      markedTowerNamespaceFind markedTowerDegreeDiskSelect () run.2.tt=some [] ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerDegreeDiskExternalView run.2.tt=markedTowerDegreeDiskExternalView cache.tt ∧
      MarkedTowerDiskSCoreAssertions vertices.elements.length (proper+1) cache := by
  let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
  let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
  have total : plain+proper+1=vertices.elements.length :=
    marked_tower_original_root_ENTIRE_proper_color_total vertices header marks
  have run := marked_tower_degree_disk_scalar_ENTIRE_execution plain proper positive cache models empty
  have count := marked_tower_original_root_ENTIRE_key_first_actual_children_census vertices header marks
  have orderEq : (plain+proper+1 : Int)=(vertices.elements.length : Int) := by omega
  rw [orderEq] at run
  change _ ∧ _
  refine ⟨run.1.trans (congrArg (fun n : Nat => Except.ok (n : Int)) count.symm),run.2.1,run.2.2.1,
    run.2.2.2.1,run.2.2.2.2.1,run.2.2.2.2.2.1,run.2.2.2.2.2.2,?_⟩
  have guard : ¬((proper+1 : Int)-1<1 ∨ (vertices.elements.length : Int)<proper+1) := by omega
  have plainEq : ((vertices.elements.length : Int)-(proper+1)).toNat=plain := by omega
  have properEq : ((proper+1 : Int)-1).toNat=proper := by omega
  have raw := marked_tower_full_root_ENTIRE_original_recursive_execution_raw_assertions
    vertices header marks (markedTowerDegreeDiskLoad cache).2
    (marked_tower_degree_disk_ENTIRE_load_models cache models)
  unfold MarkedTowerDiskSCoreAssertions
  rw [ite_eq_right guard]
  dsimp only
  rw [(marked_tower_degree_disk_ENTIRE_empty_load cache empty).1]
  dsimp only [markedTowerSourceMemoFind]
  rw [plainEq,properEq]
  exact raw.2.2.2.2.2

/-- Genuine positive-offset-two scalar requests include the disk lookup each time. -/
noncomputable def markedTowerDiskSelfcoreRequests :
    List Nat → MarkedTowerDiskContext F G K V → List (Except (Int×Int) Int)×MarkedTowerDiskContext F G K V
  | [],cache => ([],cache)
  | n::orders,cache =>
    let head := markedTowerDiskSCoreQuery n 2 cache
    let tail := markedTowerDiskSelfcoreRequests orders head.2
    (head.1::tail.1,tail.2)

noncomputable def MarkedTowerDiskSelfcoreRequestsAssertions :
    List Nat → MarkedTowerDiskContext F G K V → Prop
  | [],_ => True
  | n::orders,cache => MarkedTowerDiskSCoreAssertions n 2 cache ∧
      MarkedTowerDiskSelfcoreRequestsAssertions orders (markedTowerDiskSCoreQuery n 2 cache).2

/-- At every selfcore order the full scalar caller counts the original stock
    and discharges parent, W, wrapper, raw-stratum and mapped-slot checks. -/
theorem marked_tower_degree_disk_selfcore_ENTIRE_query (n : Nat) (domain : 2≤n)
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache)
    (empty : MarkedTowerDegreeDiskEmpty cache) :
    let run := markedTowerDiskSCoreQuery n 2 cache
    run.1=.ok (OeisLabeledSelfcoreNumber n : Int) ∧
      MarkedTowerFullCacheModels run.2 ∧ MarkedTowerDegreeDiskEmpty run.2 ∧
      markedTowerNamespaceFind markedTowerDegreeDiskSelect () run.2.tt=some [] ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerDegreeDiskExternalView run.2.tt=markedTowerDegreeDiskExternalView cache.tt ∧
      MarkedTowerDiskSCoreAssertions n 2 cache := by
  have run := marked_tower_degree_disk_scalar_ENTIRE_execution (n-2) 1 (by omega) cache models empty
  have count := marked_tower_native_selfcore_ENTIRE_root_count n domain
  have orderEq : ((n-2 : Nat)+1+1 : Int)=(n : Int) := by omega
  simp only [show ((1 : Nat) : Int)=1 from rfl] at run
  rw [orderEq,count] at run
  refine ⟨run.1,run.2.1,run.2.2.1,run.2.2.2.1,run.2.2.2.2.1,run.2.2.2.2.2.1,run.2.2.2.2.2.2,?_⟩
  let header : Fin n := ⟨0,by omega⟩
  let second : Fin n := ⟨1,by omega⟩
  have different : second≠header := by
    intro same
    have values := congrArg Fin.val same
    dsimp [header,second] at values
    omega
  have colors := marked_tower_original_selfcore_ENTIRE_proper_color_sizes (finListing n) different
  have original := marked_tower_degree_disk_scalar_ENTIRE_original_execution
    (finListing n) header (fun a => a=second) (by rw [colors.1]; omega) cache models empty
  rw [fin_listing_length,colors.1] at original
  exact original.2.2.2.2.2.2.2

/-- Arbitrary successive original scalar requests, with the actual loader and
    shared state at EACH order. No no-disk caller is substituted for execution. -/
theorem marked_tower_degree_disk_selfcore_ENTIRE_requests (orders : List Nat)
    (domain : ∀ n,n∈orders → 2≤n)
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache)
    (empty : MarkedTowerDegreeDiskEmpty cache) :
    let run := markedTowerDiskSelfcoreRequests orders cache
    run.1=orders.map (fun n => Except.ok (OeisLabeledSelfcoreNumber n : Int)) ∧
      MarkedTowerFullCacheModels run.2 ∧ MarkedTowerDegreeDiskEmpty run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerDegreeDiskExternalView run.2.tt=markedTowerDegreeDiskExternalView cache.tt ∧
      MarkedTowerDiskSelfcoreRequestsAssertions orders cache := by
  induction orders generalizing cache with
  | nil => exact ⟨rfl,models,empty,fun _ member => member,rfl,rfl,trivial⟩
  | cons n orders ih =>
    have head := marked_tower_degree_disk_selfcore_ENTIRE_query n (domain n (by simp)) cache models empty
    let headRun := markedTowerDiskSCoreQuery n 2 cache
    have tail := ih (fun n member => domain n (List.mem_cons_of_mem _ member)) headRun.2 head.2.1 head.2.2.1
    refine ⟨?_,tail.2.1,tail.2.2.1,fun key member => tail.2.2.2.1 (head.2.2.2.2.1 member),
      tail.2.2.2.2.1.trans head.2.2.2.2.2.1,tail.2.2.2.2.2.1.trans head.2.2.2.2.2.2.1,
      head.2.2.2.2.2.2.2,tail.2.2.2.2.2.2⟩
    change headRun.1::_=_
    rw [head.1,tail.1]
    rfl


noncomputable def markedTowerDiskSelfcoreIntegerSequence (nmax : Int)
    (cache : MarkedTowerDiskContext F G K V) :
    List (Except (Int×Int) Int)×MarkedTowerDiskContext F G K V :=
  if nmax<2 then ([],cache)
  else markedTowerDiskSelfcoreRequests (List.range' 2 (nmax.toNat-1)) cache

noncomputable def MarkedTowerDiskSelfcoreIntegerAssertions (nmax : Int)
    (cache : MarkedTowerDiskContext F G K V) : Prop :=
  if nmax<2 then True else
    MarkedTowerDiskSelfcoreRequestsAssertions (List.range' 2 (nmax.toNat-1)) cache

/-- The complete inclusive source schedule calls the loader before every scalar
    fallback and retains all assertions at their actual evolving entry states. -/
theorem marked_tower_degree_disk_selfcore_ENTIRE_inclusive (nmax : Int)
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache)
    (empty : MarkedTowerDegreeDiskEmpty cache) :
    let run := markedTowerDiskSelfcoreIntegerSequence nmax cache
    run.1=(List.range' 2 (nmax.toNat-1)).map (fun n => Except.ok (OeisLabeledSelfcoreNumber n : Int)) ∧
      MarkedTowerFullCacheModels run.2 ∧ MarkedTowerDegreeDiskEmpty run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerDegreeDiskExternalView run.2.tt=markedTowerDegreeDiskExternalView cache.tt ∧
      MarkedTowerDiskSelfcoreIntegerAssertions nmax cache := by
  unfold markedTowerDiskSelfcoreIntegerSequence MarkedTowerDiskSelfcoreIntegerAssertions
  by_cases small : nmax<2
  · rw [ite_eq_left small,ite_eq_left small]
    have zero : nmax.toNat-1=0 := by omega
    rw [zero,List.range'_zero,List.map_nil]
    exact ⟨rfl,models,empty,fun _ member => member,rfl,rfl,trivial⟩
  · rw [ite_eq_right small,ite_eq_right small]
    exact marked_tower_degree_disk_selfcore_ENTIRE_requests _
      (fun n member => ((selfcore_source_actual_integer_ENTIRE_inclusive_range nmax n).mp member).1)
      cache models empty

/-- Both protected native selfcore tables agree with the entire actual scalar
    loader/caller history, including every error guard and the below-offset boundary. -/
theorem marked_tower_degree_disk_selfcore_ENTIRE_native_tables (nmax : Int)
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache)
    (empty : MarkedTowerDegreeDiskEmpty cache) :
    let run := markedTowerDiskSelfcoreIntegerSequence nmax cache
    (OeisLabeledSelfcoreNativeTable nmax).map (Except.ok : Int → Except (Int×Int) Int)=run.1 ∧
      (validHeaderCompleteSelectorNativeTable .selfcore nmax).map (Except.ok : Int → Except (Int×Int) Int)=run.1 ∧
      MarkedTowerFullCacheModels run.2 ∧ MarkedTowerDegreeDiskEmpty run.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerDegreeDiskExternalView run.2.tt=markedTowerDegreeDiskExternalView cache.tt ∧
      MarkedTowerDiskSelfcoreIntegerAssertions nmax cache := by
  have run := marked_tower_degree_disk_selfcore_ENTIRE_inclusive nmax cache models empty
  refine ⟨?_,?_,run.2⟩
  · rw [selfcore_source_actual_ENTIRE_native_table,run.1,List.map_map]
    rfl
  · rw [valid_header_complete_selector_ALL_six_native_tables,run.1,List.map_map]
    simp only [validHeaderCompleteSelectorOffset,validHeaderCompleteSelectorNumber]
    congr 2

/-- ACTUAL complete-selector selfcore output joined to the original scalar
    count_labeled_s_cores(n,2) caller, preserving each independent runtime state. -/
theorem marked_tower_degree_disk_selfcore_ENTIRE_complete_selector
    {Other : Type} (nmax : Int)
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache)
    (empty : MarkedTowerDegreeDiskEmpty cache)
    (state : ValidHeaderCompleteSelectorState Other) (valid : ValidHeaderCompleteSelectorModels state) :
    let root := markedTowerDiskSelfcoreIntegerSequence nmax cache
    ∃ values updated,validHeaderCompleteSelector "labeled_reducible_selfcores" nmax state=
      some (.ok (values,updated)) ∧
      values.map (Except.ok : Int → Except (Int×Int) Int)=root.1 ∧
      ValidHeaderCompleteSelectorModels updated ∧
      updated.elections=state.elections ∧ updated.strong=state.strong ∧
      MarkedTowerFullCacheModels root.2 ∧ MarkedTowerDegreeDiskEmpty root.2 ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView root.2.tt ∧
      markedTowerFFForeignView root.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerDegreeDiskExternalView root.2.tt=markedTowerDegreeDiskExternalView cache.tt ∧
      MarkedTowerDiskSelfcoreIntegerAssertions nmax cache := by
  obtain ⟨values,updated,run,counted,updatedModels,boundary⟩ :=
    selfcore_source_actual_integer_ENTIRE_sequence_count_models nmax state.selfcore valid.2.2.1 valid.2.2.2
  have root := marked_tower_degree_disk_selfcore_ENTIRE_inclusive nmax cache models empty
  refine ⟨values,{state with selfcore := updated},?_,?_,
    ⟨valid.1,valid.2.1,updatedModels,boundary⟩,rfl,rfl,root.2⟩
  · change ((selfcoreSourceActualIntegerSequence nmax state.selfcore).map
      (fun result => (result.1,{state with selfcore := result.2}))).map Except.ok=_
    rw [run]; rfl
  · rw [counted,root.1,List.map_map]
    rfl

theorem marked_tower_degree_disk_ENTIRE_cold_empty :
    MarkedTowerDegreeDiskEmpty
      (markedTowerFullColdCache (F:=F) (G:=G) (K:=Option K) (V:=Sum MarkedTowerDegreeDisk V)) := by
  intro disk found
  cases found

/-- Unconditional absent-file cold execution joins the entire native tables
    and every recursive assertion, installing the disk inside the actual TT state. -/
theorem marked_tower_degree_disk_selfcore_ENTIRE_cold_native (nmax : Int) :
    let cache := markedTowerFullColdCache (F:=F) (G:=G) (K:=Option K) (V:=Sum MarkedTowerDegreeDisk V)
    let run := markedTowerDiskSelfcoreIntegerSequence nmax cache
    (OeisLabeledSelfcoreNativeTable nmax).map (Except.ok : Int → Except (Int×Int) Int)=run.1 ∧
      (validHeaderCompleteSelectorNativeTable .selfcore nmax).map (Except.ok : Int → Except (Int×Int) Int)=run.1 ∧
      MarkedTowerFullCacheModels run.2 ∧ MarkedTowerDegreeDiskEmpty run.2 ∧
      markedTowerFFForeignView run.2.ff=[] ∧
      markedTowerDegreeDiskExternalView run.2.tt=[] ∧
      MarkedTowerDiskSelfcoreIntegerAssertions nmax cache := by
  have native := marked_tower_degree_disk_selfcore_ENTIRE_native_tables nmax _
    (marked_tower_full_ENTIRE_cold_models (F:=F) (G:=G) (K:=Option K) (V:=Sum MarkedTowerDegreeDisk V))
    marked_tower_degree_disk_ENTIRE_cold_empty
  exact ⟨native.1,native.2.1,native.2.2.1,native.2.2.2.1,native.2.2.2.2.2.1,
    native.2.2.2.2.2.2.1,native.2.2.2.2.2.2.2⟩


/-- Once initialized, the loader reuses exactly the same disk and whole state. -/
theorem marked_tower_degree_disk_ENTIRE_load_idempotent (cache : MarkedTowerDiskContext F G K V) :
    markedTowerDegreeDiskLoad (markedTowerDegreeDiskLoad cache).2=
      ((markedTowerDegreeDiskLoad cache).1,(markedTowerDegreeDiskLoad cache).2) := by
  rw [markedTowerDegreeDiskLoad,(marked_tower_degree_disk_ENTIRE_load cache).1]

/-- Every admissible signed source input, with no hidden conversion of negative
    parameters into a successful natural-budget query. Invalid inputs return above. -/
theorem marked_tower_degree_disk_scalar_ENTIRE_signed_execution (n s : Int)
    (valid : ¬(s-1<1 ∨ n<s))
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache)
    (empty : MarkedTowerDegreeDiskEmpty cache) :
    let run := markedTowerDiskSCoreQuery n s cache
    run.1=.ok (markedTowerNativeRootKeyFirstCensus (n-s).toNat (s-1).toNat : Int) ∧
      MarkedTowerFullCacheModels run.2 ∧ MarkedTowerDegreeDiskEmpty run.2 ∧
      markedTowerNamespaceFind markedTowerDegreeDiskSelect () run.2.tt=some [] ∧
      markedTowerContextWView cache.tt ⊆ markedTowerContextWView run.2.tt ∧
      markedTowerFFForeignView run.2.ff=markedTowerFFForeignView cache.ff ∧
      markedTowerDegreeDiskExternalView run.2.tt=markedTowerDegreeDiskExternalView cache.tt := by
  have positive : 0<(s-1).toNat := by omega
  have orderEq : ((n-s).toNat : Int)+((s-1).toNat : Int)+1=n := by omega
  have rootsEq : ((s-1).toNat : Int)+1=s := by omega
  have run := marked_tower_degree_disk_scalar_ENTIRE_execution (n-s).toNat (s-1).toNat positive cache models empty
  rw [orderEq,rootsEq] at run
  exact run

/-- Every nonempty valid scalar request history leaves the disk initialized,
    rather than merely preserving a conditional empty-disk invariant. -/
theorem marked_tower_degree_disk_selfcore_ENTIRE_requests_initialized (orders : List Nat)
    (nonempty : orders≠[]) (domain : ∀ n,n∈orders → 2≤n)
    (cache : MarkedTowerDiskContext F G K V) (models : MarkedTowerFullCacheModels cache)
    (empty : MarkedTowerDegreeDiskEmpty cache) :
    markedTowerNamespaceFind markedTowerDegreeDiskSelect ()
      (markedTowerDiskSelfcoreRequests orders cache).2.tt=some [] := by
  induction orders generalizing cache with
  | nil => exact False.elim (nonempty rfl)
  | cons n orders ih =>
    have head := marked_tower_degree_disk_selfcore_ENTIRE_query n (domain n (by simp)) cache models empty
    by_cases tailEmpty : orders=[]
    · subst orders
      exact head.2.2.2.1
    · exact ih tailEmpty (fun n member => domain n (List.mem_cons_of_mem _ member))
        (markedTowerDiskSCoreQuery n 2 cache).2 head.2.1 head.2.2.1

/-- Exact cold loader boundary: no scalar call below offset two; the first
    genuine call installs [], and every following count preserves that entry. -/
theorem marked_tower_degree_disk_selfcore_ENTIRE_cold_initialization (nmax : Int) :
    let cache := markedTowerFullColdCache (F:=F) (G:=G) (K:=Option K) (V:=Sum MarkedTowerDegreeDisk V)
    markedTowerNamespaceFind markedTowerDegreeDiskSelect ()
      (markedTowerDiskSelfcoreIntegerSequence nmax cache).2.tt=
        if nmax<2 then none else some [] := by
  dsimp only
  unfold markedTowerDiskSelfcoreIntegerSequence
  by_cases small : nmax<2
  · rw [ite_eq_left small,ite_eq_left small]
    rfl
  · rw [ite_eq_right small,ite_eq_right small]
    apply marked_tower_degree_disk_selfcore_ENTIRE_requests_initialized _ ?_ ?_ _
      marked_tower_full_ENTIRE_cold_models marked_tower_degree_disk_ENTIRE_cold_empty
    · intro none
      have lengthEq := congrArg List.length none
      simp only [List.length_range',List.length_nil] at lengthEq
      omega
    · intro n member
      exact ((selfcore_source_actual_integer_ENTIRE_inclusive_range nmax n).mp member).1

end DegreeDisk
end ReducibleFlow.Formal


/-! FR533: whole original inflatable degree keys and native physical return words. -/

namespace ReducibleFlow.Formal

section WholeInflatableDegreeCoordinates
universe u v
open Classical
variable {C : Type u} {Q : Type v}

/-- Every physical target is either an internal target or the designated entry
of exactly one selected exterior column. The latter includes return columns. -/
noncomputable def markedTowerInflationOutgoingTargetLabels
    {outer : Q → Q → Prop} {owner : C → Q} {entry : Q → C}
    (entryIn : ∀ q,owner (entry q)=q) (loopless : Loopless outer)
    (data : SingleEntryInflationData outer owner entry) (a : C) :
    LabelIso {b : C // singleEntryInflationRelation data a b}
      (Sum {b : C // data.internal a b} {q : Q // data.outgoing a q}) where
  forward b := if same : owner a=owner b.val then
    .inl ⟨b.val,(single_entry_inflation_internal_iff data a b.val).mp ⟨b.property,same⟩⟩
    else .inr ⟨owner b.val,by
      rcases b.property with internal | crossed
      · exact False.elim (same (data.internal_supported a b.val internal))
      · exact crossed.2.2⟩
  backward target := match target with
    | .inl b => ⟨b.val,Or.inl b.property⟩
    | .inr q => ⟨entry q.val,(single_entry_inflation_outgoing_iff data entryIn loopless a q.val).mpr q.property |>.1⟩
  left_inverse := by
    intro b
    by_cases same : owner a=owner b.val
    · simp only [dite_eq_left same]
    · simp only [dite_eq_right same]
      apply Subtype.ext
      exact (single_entry_inflation_common_entry data a b.val (by assumption) b.property).symm
  right_inverse := by
    intro target
    cases target with
    | inl b =>
      dsimp only
      rw [dite_eq_left (data.internal_supported a b.val b.property)]
    | inr q =>
      have different : owner a≠owner (entry q.val) := by
        rw [entryIn]
        exact fun same => loopless q.val (same ▸ data.outgoing_supported a q.val q.property)
      dsimp only
      rw [dite_eq_right different]
      exact congrArg Sum.inr (Subtype.ext (entryIn q.val))

theorem marked_tower_inflation_ENTIRE_full_outdegree
    (vertices : FiniteListing C) (quotients : FiniteListing Q)
    {outer : Q → Q → Prop} {owner : C → Q} {entry : Q → C}
    (entryIn : ∀ q,owner (entry q)=q) (loopless : Loopless outer)
    (data : SingleEntryInflationData outer owner entry) (a : C) :
    graphOutDegree vertices (singleEntryInflationRelation data) a=
      graphOutDegree vertices data.internal a+
        selectionSize quotients.elements (data.outgoing a) := by
  rw [graph_outdegree_row_count,graph_outdegree_row_count,←selection_size_listing]
  let labels := markedTowerInflationOutgoingTargetLabels entryIn loopless data a
  have count := bijection_listing_length (subtypeListing vertices (singleEntryInflationRelation data a))
    (sumListing (subtypeListing vertices (data.internal a)) (subtypeListing quotients (data.outgoing a)))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans (by simp only [sumListing,List.length_append,List.length_map])

/-- The actual hierarchy positions are independent of exit placement; they
retain the WHOLE internal child hierarchy, including a whole singleton cell. -/
def MarkedTowerPhysicalInflatablePosition (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (marks : C → Prop) (a : C) : Prop :=
  frame.owner a≠frame.root ∧ ¬marks a ∧
    HierarchyDescent (markedTowerPhysicalTreeInternal frame children)
      (fun b => frame.owner b=frame.owner a) (frame.entry (frame.owner a)) (fun b => b=a) a

theorem marked_tower_physical_ENTIRE_original_inflatable_positions
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (marks : C → Prop) (a : C) :
    CanonicalInflatablePosition
      (selfcoreIndependentInflationState vertices frame.entryIn frame.root frame.outer
        (markedTowerPhysicalTreeInflationData vertices frame sources children body) marks) a ↔
      MarkedTowerPhysicalInflatablePosition frame children marks a := by
  let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
  have nodes := selfcore_independent_ALL_proper_nodes_recover_unique_physical_cell
    vertices frame.entryIn frame.root frame.outer data frame.singletonRoot frame.flat (fun b => b=a) a
  constructor
  · rintro ⟨different,unmarked,descent⟩
    exact ⟨(nodes.mp ⟨descent,fun same => different same.symm⟩).1,unmarked,
      (nodes.mp ⟨descent,fun same => different same.symm⟩).2⟩
  · rintro ⟨proper,unmarked,descent⟩
    have actual := nodes.mpr ⟨proper,descent⟩
    exact ⟨fun same => proper ((congrArg frame.owner same).trans (frame.entryIn frame.root)),unmarked,actual.1⟩

noncomputable def markedTowerPhysicalFullOutDegree
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) (a : C) : Nat :=
  graphOutDegree vertices (markedTowerPhysicalTreeInternal frame children) a+
    selectionSize frame.vertices.elements (fun q =>
      ∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a=arc.val.1,
        arc.val.2=q ∧ (sources arc).val ⟨a,ha⟩)

theorem marked_tower_physical_ENTIRE_full_outdegree
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children)) (a : C) :
    graphOutDegree vertices (markedTowerPhysicalTreeRelation (.node frame sources children)) a=
      markedTowerPhysicalFullOutDegree vertices frame sources children a := by
  rw [←marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body]
  exact marked_tower_inflation_ENTIRE_full_outdegree vertices frame.vertices frame.entryIn
    frame.outer.property.2.1 (markedTowerPhysicalTreeInflationData vertices frame sources children body) a

noncomputable def markedTowerInflatableDegreeWord
    (vertices : FiniteListing C) (E : C → C → Prop) (header : C) (marks : C → Prop) : List Nat :=
  sortedMassList ((subtypeListing vertices (fun a => a≠header ∧ ¬marks a ∧
    HierarchyDescent E (fun _ => True) header (fun b => b=a) a)).elements.map
      (fun a => graphOutDegree vertices E a.val))

noncomputable def markedTowerPhysicalInflatableDegreeWord
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) (marks : C → Prop) : List Nat :=
  sortedMassList ((subtypeListing vertices (MarkedTowerPhysicalInflatablePosition frame children marks)).elements.map
    (fun a => markedTowerPhysicalFullOutDegree vertices frame sources children a.val))

theorem marked_tower_physical_ENTIRE_original_inflatable_degree_word
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children)) (marks : C → Prop) :
    markedTowerInflatableDegreeWord vertices
      (markedTowerPhysicalTreeRelation (.node frame sources children)) (frame.entry frame.root) marks=
      markedTowerPhysicalInflatableDegreeWord vertices frame sources children marks := by
  rw [←marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body]
  let state := selfcoreIndependentInflationState vertices frame.entryIn frame.root frame.outer
    (markedTowerPhysicalTreeInflationData vertices frame sources children body) marks
  let labels := markedSubtypeLabels (⟨id,id,fun _ => rfl,fun _ => rfl⟩ : LabelIso C C) (CanonicalInflatablePosition state)
    (MarkedTowerPhysicalInflatablePosition frame children marks)
    (fun a => (marked_tower_physical_ENTIRE_original_inflatable_positions vertices frame sources children body marks a).symm)
  have perm := (label_iso_listing_permutation (inflationPositionListing state)
    (subtypeListing vertices (MarkedTowerPhysicalInflatablePosition frame children marks)) labels).map
    (fun a => markedTowerPhysicalFullOutDegree vertices frame sources children a.val)
  rw [List.map_map] at perm
  apply sorted_mass_permutation_equal
  apply List.Perm.trans _ perm
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro a _
  exact (congrArg (fun E => graphOutDegree vertices E a.val)
    (marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body)).trans
    (marked_tower_physical_ENTIRE_full_outdegree vertices frame sources children body a.val)

/-- The independent code's degree key uses its internal cells and literal
selected exterior columns, rather than the inverse original graph. -/
noncomputable def markedTowerTreeInflatableDegreeWord
    (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C) (marks : C → Prop) : List Nat :=
  match code with
  | .node frame sources children => markedTowerPhysicalInflatableDegreeWord vertices frame sources children marks

theorem marked_tower_tree_ENTIRE_original_inflatable_degree_word
    (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C) (header : C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (pins : markedTowerPhysicalTreePins code header marks) :
    markedTowerInflatableDegreeWord vertices (markedTowerPhysicalTreeRelation code) header marks=
      markedTowerTreeInflatableDegreeWord vertices code marks := by
  cases code with
  | node frame sources children =>
    rw [←pins.1]
    exact marked_tower_physical_ENTIRE_original_inflatable_degree_word vertices frame sources children body marks

theorem marked_tower_finite_native_ENTIRE_original_inflatable_degree_word
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks none) :
    markedTowerInflatableDegreeWord vertices
      (markedTowerFiniteIndependentNativeToOriginal fuel vertices header marks finite).val.val header marks=
      markedTowerTreeInflatableDegreeWord vertices (markedTowerFinitePhysicalCodesDecode fuel vertices finite.val) marks := by
  rw [marked_tower_finite_independent_native_to_original_ENTIRE_graph]
  exact marked_tower_tree_ENTIRE_original_inflatable_degree_word vertices _ header marks
    finite.property.2.1 finite.property.2.2.2.1

/-- BOTH full graph/code inverses restrict to every complete inflatable-degree
key. No bound on the degree word or original graph order is required. -/
noncomputable def markedTowerInflatableDegreeFiberLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (word : List Nat) :
    LabelIso
      {finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none //
        markedTowerTreeInflatableDegreeWord vertices
          (markedTowerFinitePhysicalCodesDecode _ vertices finite.val) marks=word}
      {graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks //
        markedTowerInflatableDegreeWord vertices graph.val.val header marks=word} :=
  markedSubtypeLabels (markedTowerFiniteIndependentNativeOriginalLabels vertices header marks) _ _
    (fun finite => Iff.of_eq (congrArg (fun key : List Nat => key=word)
      (marked_tower_finite_native_ENTIRE_original_inflatable_degree_word _ vertices header marks finite)))

theorem marked_tower_ENTIRE_original_inflatable_degree_key_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (word : List Nat) :
    selectionSize (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements
      (fun graph => markedTowerInflatableDegreeWord vertices graph.val.val header marks=word)=
    selectionSize (markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none).elements
      (fun finite => markedTowerTreeInflatableDegreeWord vertices
        (markedTowerFinitePhysicalCodesDecode _ vertices finite.val) marks=word) := by
  rw [←selection_size_listing,←selection_size_listing]
  let labels := markedTowerInflatableDegreeFiberLabels vertices header marks word
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

/-- These are all-order finite graph censuses, not a replacement for the
production refined evaluator. Its key-for-key loop/cache bridge is separate. -/
noncomputable def markedTowerOriginalInflatableDegreeCensus
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) : FiniteWeightedTable (List Nat) :=
  weightedTableCompact ((markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.map
    (fun graph => (markedTowerInflatableDegreeWord vertices graph.val.val header marks,(1 : Int))))

noncomputable def markedTowerIndependentInflatableDegreeCensus
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) : FiniteWeightedTable (List Nat) :=
  weightedTableCompact
    ((markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none).elements.map
      (fun finite => (markedTowerTreeInflatableDegreeWord vertices
        (markedTowerFinitePhysicalCodesDecode _ vertices finite.val) marks,(1 : Int))))

theorem marked_tower_ENTIRE_original_inflatable_degree_observation
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (observe : List Nat → Int) :
    weightedTableObservation (markedTowerOriginalInflatableDegreeCensus vertices header marks) observe=
      weightedTableObservation (markedTowerIndependentInflatableDegreeCensus vertices header marks) observe := by
  unfold markedTowerOriginalInflatableDegreeCensus markedTowerIndependentInflatableDegreeCensus
  rw [weighted_table_compact_observation,weighted_table_compact_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
  exact (weighted_sum_relabel_integer
    (markedTowerFiniteIndependentNativePopulationListing (2*vertices.elements.length+1) vertices header marks none)
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
    (markedTowerFiniteIndependentNativeOriginalLabels vertices header marks) _ _
    (fun finite => (congrArg observe
      (marked_tower_finite_native_ENTIRE_original_inflatable_degree_word _ vertices header marks finite)).symm)).symm

theorem marked_tower_ENTIRE_original_inflatable_degree_coefficient
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (word : List Nat) :
    weightedTableLookup (markedTowerOriginalInflatableDegreeCensus vertices header marks) word=
      weightedTableLookup (markedTowerIndependentInflatableDegreeCensus vertices header marks) word :=
  marked_tower_ENTIRE_original_inflatable_degree_observation vertices header marks _

/-- The marked return placeholder is excluded before lifting physical shots.
Its flag is retained separately, exactly as in the refined native slot key. -/
noncomputable def markedTowerInflationNonReturnDegree
    (vertices : FiniteListing C) (quotients : FiniteListing Q)
    {outer : Q → Q → Prop} {owner : C → Q} {entry : Q → C}
    (data : SingleEntryInflationData outer owner entry) (ret : Option Q) (a : C) : Nat :=
  graphOutDegree vertices data.internal a+
    selectionSize quotients.elements (fun q => ret≠some q ∧ data.outgoing a q)

noncomputable def markedTowerInflationReturnShot
    {outer : Q → Q → Prop} {owner : C → Q} {entry : Q → C}
    (data : SingleEntryInflationData outer owner entry) (ret : Option Q) (a : C) : Bool :=
  decide (∃ q,ret=some q ∧ data.outgoing a q)

theorem marked_tower_inflation_ENTIRE_return_shot
    {outer : Q → Q → Prop} {owner : C → Q} {entry : Q → C}
    (entryIn : ∀ q,owner (entry q)=q) (loopless : Loopless outer)
    (data : SingleEntryInflationData outer owner entry) (ret : Option Q) (a : C)
    (outside : ret≠some (owner a)) :
    levelActualReturnShot (singleEntryInflationRelation data) (ret.map entry) a=
      markedTowerInflationReturnShot data ret a := by
  unfold levelActualReturnShot markedTowerInflationReturnShot
  apply decide_eq_decide.mpr
  cases ret with
  | none => simp
  | some q =>
    have different : owner a≠q := fun same => outside (congrArg some same.symm)
    constructor
    · rintro ⟨b,equal,edge⟩
      have point : entry q=b := Option.some.inj equal
      subst b
      exact ⟨q,rfl,(single_entry_inflation_outgoing_iff data entryIn loopless a q).mp ⟨edge,different⟩⟩
    · rintro ⟨r,equal,shot⟩
      have point : q=r := Option.some.inj equal
      subst r
      exact ⟨entry q,rfl,(single_entry_inflation_outgoing_iff data entryIn loopless a q).mpr shot |>.1⟩

theorem marked_tower_inflation_ENTIRE_nonreturn_degree
    (vertices : FiniteListing C) (quotients : FiniteListing Q) (root : Q)
    {outer : Q → Q → Prop} {owner : C → Q} {entry : Q → C}
    (entryIn : ∀ q,owner (entry q)=q) (loopless : Loopless outer)
    (data : SingleEntryInflationData outer owner entry) (ret : Option Q) (a : C)
    (outside : ret≠some (owner a)) :
    levelActualNonReturnDegree vertices (singleEntryInflationRelation data) (ret.map entry) a=
      markedTowerInflationNonReturnDegree vertices quotients data ret a := by
  have actual := level_actual_out_degree_split vertices (singleEntryInflationRelation data) (ret.map entry) a
  have quotient := level_actual_out_degree_split quotients (fun _ q => data.outgoing a q) ret root
  have row := (graph_outdegree_row_count vertices (singleEntryInflationRelation data) a).trans
    (selection_size_listing vertices (singleEntryInflationRelation data a))
  change graphOutDegree vertices (singleEntryInflationRelation data) a=
    bipartiteOutDegree vertices (singleEntryInflationRelation data) a at row
  rw [←row,marked_tower_inflation_ENTIRE_full_outdegree vertices quotients entryIn loopless data a,
    marked_tower_inflation_ENTIRE_return_shot entryIn loopless data ret a outside] at actual
  change selectionSize quotients.elements (data.outgoing a)=
    selectionSize quotients.elements (fun q => ret≠some q ∧ data.outgoing a q)+
      bitValue (markedTowerInflationReturnShot data ret a) at quotient
  unfold markedTowerInflationNonReturnDegree
  omega

/-- The complete physical base-degree/return-flag pair is obtained from actual
internal targets and the parent's independent selected source columns. -/
theorem marked_tower_physical_ENTIRE_refined_inflatable_slot
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (ret : Option frame.quotient) (a : C) (outside : ret≠some (frame.owner a)) :
    let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
    (levelActualNonReturnDegree vertices (markedTowerPhysicalTreeRelation (.node frame sources children)) (ret.map frame.entry) a,
      levelActualReturnShot (markedTowerPhysicalTreeRelation (.node frame sources children)) (ret.map frame.entry) a)=
      (markedTowerInflationNonReturnDegree vertices frame.vertices data ret a,
        markedTowerInflationReturnShot data ret a) := by
  rw [←marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body]
  exact Prod.ext
    (marked_tower_inflation_ENTIRE_nonreturn_degree vertices frame.vertices frame.root frame.entryIn
      frame.outer.property.2.1 _ ret a outside)
    (marked_tower_inflation_ENTIRE_return_shot frame.entryIn frame.outer.property.2.1 _ ret a outside)

/-- The genuine native return is a singleton physical cell. Consequently its
entry is the original return vertex and every ordinary position is outside it. -/
theorem marked_tower_physical_native_ENTIRE_return_coordinates
    (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (marks : C → Prop) (ret : Option C)
    (native : MarkedTowerPhysicalTreeNativeLevels (.node frame sources children) marks ret) :
    (ret.map frame.owner).map frame.entry=ret ∧
      ∀ a,ret≠some a → ret.map frame.owner≠some (frame.owner a) := by
  cases ret with
  | none => simp
  | some fresh =>
    have singleton := marked_tower_physical_native_return_ENTIRE_singleton frame marks fresh native.1
    constructor
    · exact congrArg some (singleton (frame.entry (frame.owner fresh)) (frame.entryIn _))
    · intro a ordinary same
      have point := singleton a (Option.some.inj same).symm
      exact ordinary (congrArg some point.symm)

theorem marked_tower_physical_native_ENTIRE_refined_inflatable_slot
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (marks : C → Prop) (ret : Option C)
    (native : MarkedTowerPhysicalTreeNativeLevels (.node frame sources children) marks ret)
    (a : C) (ordinary : ret≠some a) :
    let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
    (levelActualNonReturnDegree vertices (markedTowerPhysicalTreeRelation (.node frame sources children)) ret a,
      levelActualReturnShot (markedTowerPhysicalTreeRelation (.node frame sources children)) ret a)=
      (markedTowerInflationNonReturnDegree vertices frame.vertices data (ret.map frame.owner) a,
        markedTowerInflationReturnShot data (ret.map frame.owner) a) := by
  have coordinates := marked_tower_physical_native_ENTIRE_return_coordinates frame sources children marks ret native
  have slots := marked_tower_physical_ENTIRE_refined_inflatable_slot vertices frame sources children body
    (ret.map frame.owner) a (coordinates.2 a ordinary)
  rw [coordinates.1] at slots
  exact slots

/-- The complete refined word excludes the synthetic return and sorts by the
literal source tuple order, retaining base degree AND the return-shot flag. -/
noncomputable def markedTowerRefinedInflatableWord
    (vertices : FiniteListing C) (E : C → C → Prop) (header : C)
    (marks : C → Prop) (ret : Option C) : List (Nat×Bool) :=
  ((subtypeListing vertices (fun a => ret≠some a ∧ a≠header ∧ ¬marks a ∧
    HierarchyDescent E (fun _ => True) header (fun b => b=a) a)).elements.map
      (fun a => (levelActualNonReturnDegree vertices E ret a.val,levelActualReturnShot E ret a.val))).mergeSort
        markedTowerLevelRawChildLE

noncomputable def markedTowerPhysicalRefinedInflatableWord
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (marks : C → Prop) (ret : Option C) : List (Nat×Bool) :=
  let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
  ((subtypeListing vertices (fun a => ret≠some a ∧
    MarkedTowerPhysicalInflatablePosition frame children marks a)).elements.map
      (fun a => (markedTowerInflationNonReturnDegree vertices frame.vertices data (ret.map frame.owner) a.val,
        markedTowerInflationReturnShot data (ret.map frame.owner) a.val))).mergeSort markedTowerLevelRawChildLE

theorem marked_tower_physical_native_ENTIRE_original_refined_inflatable_word
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
      {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (body : MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children))
    (marks : C → Prop) (ret : Option C)
    (native : MarkedTowerPhysicalTreeNativeLevels (.node frame sources children) marks ret) :
    markedTowerRefinedInflatableWord vertices
      (markedTowerPhysicalTreeRelation (.node frame sources children)) (frame.entry frame.root) marks ret=
      markedTowerPhysicalRefinedInflatableWord vertices frame sources children body marks ret := by
  let E := markedTowerPhysicalTreeRelation (.node frame sources children)
  let original := fun a => ret≠some a ∧ a≠frame.entry frame.root ∧ ¬marks a ∧
    HierarchyDescent E (fun _ => True) (frame.entry frame.root) (fun b => b=a) a
  let physical := fun a => ret≠some a ∧ MarkedTowerPhysicalInflatablePosition frame children marks a
  have positions (a : C) : original a ↔ physical a := by
    apply and_congr Iff.rfl
    dsimp only [E]
    rw [←marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body]
    exact marked_tower_physical_ENTIRE_original_inflatable_positions vertices frame sources children body marks a
  let labels := markedSubtypeLabels (⟨id,id,fun _ => rfl,fun _ => rfl⟩ : LabelIso C C)
    original physical (fun a => (positions a).symm)
  let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
  let key := fun a : {a // physical a} =>
    (markedTowerInflationNonReturnDegree vertices frame.vertices data (ret.map frame.owner) a.val,
      markedTowerInflationReturnShot data (ret.map frame.owner) a.val)
  have perm := (label_iso_listing_permutation
    (subtypeListing vertices original) (subtypeListing vertices physical) labels).map key
  rw [List.map_map] at perm
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  apply List.Perm.trans _ perm
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro a _
  exact marked_tower_physical_native_ENTIRE_refined_inflatable_slot vertices frame sources children body marks ret native a.val a.property.1

end WholeInflatableDegreeCoordinates
end ReducibleFlow.Formal

